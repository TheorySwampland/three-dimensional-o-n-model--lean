module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An error bound and stability under fixed shifts give a single
comparison constant on all finite blocks along the visit filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter

theorem neighbor {E : Type*} [NormedAddCommGroup E] {w ε : ℕ → ℝ} {z : ℕ → E}
    {l : Filter ℕ} {c C : ℝ} (hl : l ≤ atTop)
    (hε : ∀ k : ℕ, ∀ᶠ n in l, ∀ i, Nat.dist n i ≤ k → ε n ≤ 2 * ε i)
    (hb : ∀ n, ε n ≤ w n) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ᶠ n in atTop, ‖z n‖ ≤ C * w n)
    (hd : ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖z n‖)
    (hs : ∀ j : ℤ, ∀ᶠ n in l, 2 * ε n ≤ w n → ‖z (move j n) - z n‖ ≤ (c / 2) * w n) :
    Uniform l w (max 4 (2 * C / c)) := by
  intro k
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  have hstep (d : ℕ) := (hs (d : ℤ)).and (hs (-(d : ℤ)))
  filter_upwards [hε k, hd, (eventually_ge_atTop (N + k)).filter_mono hl,
    (eventually_all_finset (Finset.range (k + 1))).mpr (fun d _ => hstep d)]
    with n herror hlower hn hlocal
  intro i hi
  have hNi : N ≤ i := by unfold Nat.dist at hi; omega
  have hupper := hN i hNi
  have hwi : 0 ≤ w i := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hupper) hC
  by_cases hlarge : 2 * ε n ≤ w n
  · have hzi : ‖z i - z n‖ ≤ (c / 2) * w n := by
      rcases le_total n i with hni | hin
      · rw [Nat.dist_eq_sub_of_le hni] at hi
        have hm : move (↑(i - n : ℕ) : ℤ) n = i := by unfold move; omega
        rw [← hm]
        exact (hlocal (i - n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).1 hlarge
      · rw [Nat.dist_eq_sub_of_le_right hin] at hi
        have hm : move (-(↑(n - i : ℕ) : ℤ)) n = i := by unfold move; omega
        rw [← hm]
        exact (hlocal (n - i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).2 hlarge
    have htriangle := norm_le_norm_add_norm_sub' (z n) (z i)
    rw [norm_sub_rev] at htriangle
    have hpay : c * w n ≤ (2 * C) * w i := by
      linarith only [hlower hlarge, hzi, htriangle, hupper]
    have hcompare : w n ≤ (2 * C / c) * w i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm (w n)]
      exact hpay
    exact hcompare.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwi)
  · have hcompare : w n ≤ 4 * w i := by
      linarith only [lt_of_not_ge hlarge, herror i hi, hb i]
    exact hcompare.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwi)

theorem near_error {l : Filter ℕ} {ℓ β : ℝ} (hl : l ≤ atTop) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hβ' : β < 1) (s₀ : ℝ) :
    ∀ k : ℕ, ∀ᶠ n in l, ∀ i, Nat.dist n i ≤ k →
      error β (time s₀ ℓ n) ≤ 2 * error β (time s₀ ℓ i) := by
  intro k
  have hR : 0 < ℓ * ((k : ℝ) + 1) := by positivity
  filter_upwards [((tendsto_time s₀ hℓ).eventually
    (Source.error_window hβ hβ' _ hR)).filter_mono hl] with n hn
  intro i hi
  apply hn (time s₀ ℓ i)
  have hdist : |(i : ℝ) - (n : ℝ)| = (Nat.dist n i : ℝ) := by
    rcases le_total n i with hni | hin
    · rw [Nat.dist_eq_sub_of_le hni, Nat.cast_sub hni,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hni))]
    · rw [abs_sub_comm (i : ℝ), Nat.dist_eq_sub_of_le_right hin, Nat.cast_sub hin,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hin))]
  rw [show time s₀ ℓ i - time s₀ ℓ n = ℓ * ((i : ℝ) - (n : ℝ)) by unfold time; ring,
    abs_mul, abs_of_pos hℓ, hdist]
  refine mul_le_mul_of_nonneg_left ?_ hℓ.le
  exact (show (Nat.dist n i : ℝ) ≤ k by exact_mod_cast hi).trans (le_add_of_nonneg_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
