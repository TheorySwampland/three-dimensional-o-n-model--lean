module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Box
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Grid
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.FunProp

/-! The four-functions inequality on a box by equal-mass product grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter
open scoped unitInterval
open Moderate.Coupling (gridMean upper monotone_upper tendsto_gridMean)

variable {ι : Type} [Fintype ι]
local notation "E" => (ι → ℝ)

private theorem four_cube {f g h k : (ι → I) → ℝ}
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) (ck : Continuous k)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hc : ∀ x y, f x * g y ≤ h (x ⊔ y) * k (x ⊓ y)) :
    (∫ x, f x) * (∫ y, g y) ≤ (∫ x, h x) * ∫ y, k y := by
  classical
  refine le_of_tendsto_of_tendsto'
    ((tendsto_gridMean cf).mul (tendsto_gridMean cg))
    ((tendsto_gridMean ch).mul (tendsto_gridMean ck)) fun n => ?_
  let U : (ι → Fin (n + 1)) → ι → I := fun v i => upper n (v i)
  have hm := four_functions_theorem_univ (f ∘ U) (g ∘ U) (k ∘ U) (h ∘ U)
    (fun _ => hf _) (fun _ => hg _) (fun _ => hk _) (fun _ => hh _) fun x y => by
      have hi : U (x ⊓ y) = U x ⊓ U y := funext fun i => (monotone_upper n).map_inf _ _
      have hs : U (x ⊔ y) = U x ⊔ U y := funext fun i => (monotone_upper n).map_sup _ _
      simpa only [Function.comp_apply, hi, hs, mul_comm (k _)] using hc (U x) (U y)
  rw [mul_comm _ (∑ i, (h ∘ U) i)] at hm
  simp only [gridMean]
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left hm (mul_self_nonneg _)

theorem four_box {d : E} (hd : ∀ i, 0 < d i) {f g h k : E → ℝ}
    (cf : ContinuousOn f (Icc 0 d)) (cg : ContinuousOn g (Icc 0 d))
    (ch : ContinuousOn h (Icc 0 d)) (ck : ContinuousOn k (Icc 0 d))
    (hf : ∀ x ∈ Icc 0 d, 0 ≤ f x) (hg : ∀ x ∈ Icc 0 d, 0 ≤ g x)
    (hh : ∀ x ∈ Icc 0 d, 0 ≤ h x) (hk : ∀ x ∈ Icc 0 d, 0 ≤ k x)
    (hc : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, f x * g y ≤ h (x ⊔ y) * k (x ⊓ y)) :
    (∫ x in Icc 0 d, f x) * (∫ y in Icc 0 d, g y) ≤
      (∫ x in Icc 0 d, h x) * ∫ y in Icc 0 d, k y := by
  let F : (ι → I) → E := fun x i => d i * (x i).val
  have hF : Continuous F := by unfold F; fun_prop
  have hm (x : ι → I) : F x ∈ Icc 0 d :=
    ⟨fun i => mul_nonneg (hd i).le (x i).property.1,
      fun i => mul_le_of_le_one_right (hd i).le (x i).property.2⟩
  have hf' (i : ι) : Monotone (fun t : I => d i * t.val) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (hd i).le
  rw [integral_box_of_continuousOn hd cf, integral_box_of_continuousOn hd cg,
    integral_box_of_continuousOn hd ch, integral_box_of_continuousOn hd ck]
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_left (four_cube
    (cf.comp_continuous hF hm) (cg.comp_continuous hF hm)
    (ch.comp_continuous hF hm) (ck.comp_continuous hF hm)
    (fun _ => hf _ (hm _)) (fun _ => hg _ (hm _)) (fun _ => hh _ (hm _))
    (fun _ => hk _ (hm _)) ?_) (mul_self_nonneg _)
  intro x y
  have hi : F (x ⊓ y) = F x ⊓ F y := funext fun i => (hf' i).map_inf _ _
  have hs : F (x ⊔ y) = F x ⊔ F y := funext fun i => (hf' i).map_sup _ _
  change f (F x) * g (F y) ≤ h (F (x ⊔ y)) * k (F (x ⊓ y))
  rw [hi, hs]
  exact hc _ (hm x) _ (hm y)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
