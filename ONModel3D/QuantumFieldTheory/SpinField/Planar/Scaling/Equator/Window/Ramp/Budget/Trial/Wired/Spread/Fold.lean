module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Partner

/-! Transport the common exterior label through the tilted kernel.
Only the ordinary column sum and a lower bound for selected partners
enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Thermal.Length.Arrival (four four_nonneg)
open Current.Twist.Row Current.Twist.Row.Label.Diagonal

variable {I E J R α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype J] [Fintype R] [DecidableEq J]

def fold (K : ℝ) : ℝ := 4 * Label.Diagonal.slope (K^2) * K^2 * step K

theorem fold_pos {K : ℝ} (h : 1 ≤ K) : 0 < fold K :=
  mul_pos (mul_pos (mul_pos (by norm_num) (slope_pos (one_le_pow₀ h)))
    (pow_pos (zero_lt_one.trans_le h) _)) (step_pos h)

variable {G : Graph I E} {A : Graph J R} {D B V F : Finset α} {P : α → I}
    {Q : α → J} {a : J} {K g b : ℝ} {i j : α}
    (h : Local G 1 D P B K g b) (t : Lift G A D P Q a K)

namespace Lift

include h t

theorem restrict (hi : i ∈ D) :
    ∃ F ⊆ D, 5 * (D.card:ℝ) ≤ 8 * F.card ∧
      b * (∑ j ∈ F, four A a a (Q i) (Q j) 1) ≤
        fold K * D.card * g * four A a a (Q i) (Q i) 1 := by
  obtain ⟨V,s⟩ := h.spread i hi
  obtain ⟨F,hf,hv,hc,hl⟩ := t.partners h hi s
  refine ⟨F,hf,hc,?_⟩
  have hy := t.positive i hi
  have hk : 1 ≤ K^2 := one_le_pow₀ h.one
  have hr := step_pos h.one
  have hs := slope_pos hk
  have hM := mul_nonneg hs.le (mul_nonneg
    (mul_nonneg (sq_nonneg K) h.card_pos.le) h.positive.le)
  let p := evaluation (Q i) / evaluation a
  have he (u : J) : (1 : J → ℝ) u = 1 := rfl
  have hlo (u) (hu : u ∈ F) : b / step K ≤ kernel A 1 p (Q i) (Q u) := by
    rw [div_le_iff₀ hr]
    apply le_of_mul_le_mul_left _ hy
    unfold p
    rw [← mul_assoc, reverse_four (he _) hy (he _) (he _), mul_comm _ (step K),
      mul_comm (response ..)]
    have hw : four A (Q u) a (Q i) (Q i) 1 = four A a (Q u) (Q i) (Q i) 1 := by
      unfold four
      rw [add_comm (Pi.single a _)]
    rw [hw]
    exact hl u hu
  have hhi (z) (hz : z ∈ F) :
      (∑ u ∈ F, kernel A 1 p (Q u) (Q z)) ≤ Label.Diagonal.slope (K^2) * (K^2 * D.card * g) := by
    have ht (u) (hu : u ∈ F) : kernel A 1 p (Q u) (Q z) ≤
        Label.Diagonal.slope (K^2) * (K * response G 1 (P z) (P u)) := by
      have hl' := (h.lower z (h.inside (hf hz)) u (h.inside (hf hu))).trans
        (t.lower z (hf hz) u (hf hu))
      have hK : K ≤ cap (K^2) := (le_self_pow₀ h.one (by decide : 2 ≠ 0)).trans (cap_lower hk)
      have hw := (t.ratio u (hf hu) i hi).trans (mul_le_mul_of_nonneg_right hK hy.le)
      exact (reverse_upper hk h.positive (he _) (he _) (he _) hy hl'
        (t.leg hi s (hf hz) (hv hz) h.pos.le) hw).trans
          (mul_le_mul_of_nonneg_left (t.upper z (hf hz) u (hf hu)) hs.le)
    refine (Finset.sum_le_sum ht).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    refine (mul_le_mul_of_nonneg_left (h.sum (h.inside (hf hz)) (hf.trans h.inside))
      h.pos.le).trans_eq ?_
    ring
  have ht := transport A 1 p (reverse_pos (he _) hy) F Q (t.injective.mono hf) (Q i) a
    (div_pos h.double hr) hM (mul_nonneg (Real.sqrt_nonneg ((1 : J → ℝ) a)) hy.le)
    hlo hhi (fun u => four A a a (Q i) u 1) (reverse_end (he _) hy (he _) a)
    (fun u _ => reverse_end (he _) hy (he _) a)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at ht
  exact ht.trans_eq (by unfold fold; ring)

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
end
