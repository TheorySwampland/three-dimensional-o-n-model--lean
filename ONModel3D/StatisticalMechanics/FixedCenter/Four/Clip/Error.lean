module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Mass
import Mathlib.Tactic

/-! Charging the Gaussian boundary term by the expected comparison observable.
Clamping the predictable state test changes no integral with the clipped weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

variable {rev : Bool} {j : Fin m} {i : ι}
  {G M : Column m → ℝ} {H : State Unit → ℝ}
variable {B C : ℝ}

theorem Slice.error (a : Slice rev j K L A G M H)
    (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) (hA : 0 ≤ A)
    (hκ : 1/2 ≤ κ m Δ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : Comparable K 2 B G) (hc : Comparable K A C M) :
    (∫ w, |clamp C H (X w (Innovation.node rev j))| * (B * F K w ()) ∂law m Unit Δ) ≤
      16*A*Real.exp (-(K^2/(32*b)))/K * ∫ w, M w * (χ K w () * G w) ∂law m Unit Δ := by
  let P (w : Column m) := M w * (χ K w () * G w)
  have hp : 0 ≤ ∫ w, P w ∂law m Unit Δ :=
    integral_nonneg fun w => (hg.product hc hK hB hC w).1
  have hr : C*B ≤ 4*A * ∫ w, P w ∂law m Unit Δ :=
    hg.mass_le hc hK hB hC a.measG a.measM hκ
  let c := 4*A * ∫ w, P w ∂law m Unit Δ
  have h₁ (w : Column m) : |clamp C H (X w (Innovation.node rev j))| * (B * F K w ()) ≤
      c * F K w () := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (abs_clamp hC _ _) hB).trans hr) (F_nonneg hK _ _)
  have hi := (integrable_F m Δ K ()).const_mul c
  refine (integral_mono_of_nonneg (ae_of_all _ (fun w =>
    mul_nonneg (abs_nonneg _) (mul_nonneg hB (F_nonneg hK w ()))))
      hi (ae_of_all _ h₁)).trans ?_
  rw [integral_const_mul]
  have hc' : 0 ≤ c := by unfold c; positivity
  refine (mul_le_mul_of_nonneg_left (integral_F m () hΔ hb hm hK) hc').trans_eq ?_
  unfold c P
  ring

theorem Slice.clamp_mul (a : Slice rev j K L A G M H) (hK : 0 < K)
    (hc : Comparable K A C M) (w : Column m) :
    clamp C H (X w (Innovation.node rev j)) * (χ K w () * G w) =
      H (X w (Innovation.node rev j)) * (χ K w () * G w) ∧
    |clamp C H (X w (Innovation.node rev j))| * (χ K w () * G w) =
      |H (X w (Innovation.node rev j))| * (χ K w () * G w) := by
  by_cases hw : maximum w () < K
  · rw [clamp_eq ((a.score w hw).trans (hc w hw).2.1)]
    exact ⟨rfl,rfl⟩
  simp [χ_eq_zero hK (le_of_not_gt hw)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
