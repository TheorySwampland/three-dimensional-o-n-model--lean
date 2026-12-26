module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Squaring a nonnegative test gives an integrable majorant for
the product required by the one-edge insertion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {m : ℕ} {β Δ D p : ℝ}

def weighted (β D : ℝ) := 1 + constant β + D

theorem weighted_bound (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    {H : Sample m → ℝ} (hf : Measurable H) (hn : ∀ x, 0 ≤ H x)
    (hi : Integrable (fun x => H x ^ 2) (law β m Δ) ∧
      (∫ x, H x ^ 2 ∂law β m Δ) ≤ D) :
    Integrable (fun x => bound β x * H x) (law β m Δ) ∧
    (∫ x, bound β x * H x ∂law β m Δ) ≤ weighted β D := by
  obtain ⟨hj,hu⟩ := fourth hβ hΔ hm
  have hk := (integrable_const 1).fun_add hj
  refine comparison ((continuous_bound β).measurable.mul hf) (fun x =>
    mul_nonneg (Real.exp_pos _).le (hn x)) ?_ (hk.fun_add hi.1) ?_
  · intro x
    nlinarith only [sq_nonneg (bound β x - H x), sq_nonneg (bound β x ^ 2 - 1),
      sq_nonneg (H x), sq_nonneg (bound β x)]
  rw [integral_add hk hi.1, integral_add (integrable_const _) hj, integral_const,
    probReal_univ, one_smul]
  exact add_le_add (add_le_add_right hu _) hi.2

theorem weighted_center (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (hp : -1 < p) (l : Bool) :
    Integrable (fun x => bound β x * ‖x.1 l‖ ^ p) (law β m Δ) ∧
    (∫ x, bound β x * ‖x.1 l‖ ^ p ∂law β m Δ) ≤ weighted β (moment β (p*2)) := by
  refine weighted_bound hβ hΔ hm ((center_preserving β m Δ l).measurable.norm.pow_const p)
    (fun _ => by positivity) ?_
  have h := center_moment m Δ hβ (show -2 < p*2 by linarith) l
  simpa only [← Real.rpow_mul_natCast (norm_nonneg _) p 2, Nat.cast_ofNat] using h

theorem weighted_leaf (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (hp : -1 < p) (i : Arm) (j : Fin m) :
    Integrable (fun x => bound β x * ‖x.2 i j‖ ^ p) (law β m Δ) ∧
    (∫ x, bound β x * ‖x.2 i j‖ ^ p ∂law β m Δ) ≤ weighted β (moment β (p*2)) := by
  refine weighted_bound hβ hΔ hm ((leaf_preserving β hΔ i j).measurable.norm.pow_const p)
    (fun _ => by positivity) ?_
  have h := leaf_moment hβ hΔ hm (show -2 < p*2 by linarith) i j
  simpa only [← Real.rpow_mul_natCast (norm_nonneg _) p 2, Nat.cast_ofNat] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
