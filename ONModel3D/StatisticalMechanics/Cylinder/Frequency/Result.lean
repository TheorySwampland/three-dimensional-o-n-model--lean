module

public import ONModel3D.StatisticalMechanics.Cylinder.Frequency.Scale
import Mathlib.Tactic

/-! At low frequencies use the transverse comparison and at high
frequencies bound both spectra by their reciprocal-square envelopes.
The longitudinal mode has zero target throughout the interval. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (lower upper)

variable {N : ℕ+} {β ρ m δ d : ℝ} {M : ℕ} [NeZero M]

theorem Weighted.power (hw : Weighted N β ρ m M d)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower d L) (2 * upper d L),
      ∀ k : Frequency, |scaledSpectrum N L β ρ m M t 0 k| ≤ C / Real.sqrt L.val)
    (hr : Rough N β ρ m M δ) (hd : 0 < d) (hd' : d < 1/1000)
    (hδ : 0 < δ) (hδ' : δ < d/256) : Power N β ρ m M δ (d/16) := by
  obtain ⟨A,hA,ha⟩ := hw
  obtain ⟨B,hB,hb⟩ := hl
  obtain ⟨D,hD,hf⟩ := hr
  let C := max A (max B (D+(M:ℝ)^2))
  have ha' : A ≤ C := le_max_left ..
  have hb' : B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hf' : D + (M:ℝ)^2 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hA.trans_le ha',?_⟩
  filter_upwards [ha,hb,hf,restrict (by linarith : δ < d)] with L h₁ h₂ h₃ hs t ht i k hk
  let x := (L.val:ℝ)^(d/16)
  have hx : 0 < x := Real.rpow_pos_of_pos (width_pos L) _
  obtain ⟨hx₁,hux,hx₂,he⟩ := height_scale hd hd' hδ' L
  have hu := Excess.upper_pos δ L
  have hh := height_pos k
  have hr' := h₃ t ht i k hk
  refine ⟨?_, hr'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (sq_nonneg _)).trans hf') hu.le)
    (sq_nonneg _))⟩
  have ht' := hs ht
  by_cases hi : i = 0
  · subst i
    rw [Shape.target,ite_eq_left rfl,sub_zero]
    have hl' : t ≤ 2 * upper d L := ht'.2.trans
      (le_mul_of_one_le_left (Excess.upper_pos _ _).le one_le_two)
    exact (h₂ t ⟨ht'.1,hl'⟩ k).trans
      ((div_le_div_of_nonneg_left hB.le hx hx₂).trans (div_le_div_of_nonneg_right hb' hx.le))
  have hp := (Excess.lower_pos δ L).trans_le ht.1
  have hut : 1 ≤ upper δ L * t := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hu).mp ((Excess.lower_eq δ L).symm.trans_le ht.1)
  rcases le_total (height k) x with hlow|hhigh
  · have hxt := hut.trans (mul_le_mul_of_nonneg_right hux hp.le)
    exact (below hx₁ hxt hh.le hlow hA.le
      (Real.rpow_pos_of_pos (width_pos L) _).le he (h₁ t ht' i hi k hk)).trans
        (div_le_div_of_nonneg_right ha' hx.le)
  · have hu₁ : 1 ≤ upper δ L := Real.one_le_rpow (by exact_mod_cast L.pos) hδ.le
    have htarget := (target_le M hp i k).trans (propagator_le (NeZero.pos M) hu₁ hp hut k)
    refine (abs_sub _ _).trans ((add_le_add hr' htarget).trans ?_)
    rw [← add_div,← add_mul]
    exact (above hx hux hhigh (by positivity)).trans (div_le_div_of_nonneg_right hf' hx.le)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
