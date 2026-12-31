module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Rung
import Mathlib.Tactic.NormNum

/-! The expansion of a fixed vector can be read by any continuous
exterior functional, including that of a different period. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Channel (rest)
open scoped Ring

variable {X Y Z W : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : X →L[ℝ] X} {f : Y →L[ℝ] X} {g : X →L[ℝ] Y} {D : Y →L[ℝ] Y} {β : ℝ}

/-- The right column still uses the first network's dual pairing. -/
theorem mixed_sum (h : Control t f g D β) (hβ : 0 ≤ β) (G : X →L[ℝ] Z)
    (e : W →L[ℝ] X) (he : ∀ w, β • t (e w) = e w) :
    HasSum (fun n : ℕ => (β^(n+1) • G.comp ((rest t f g D ^ n).comp (t.comp f))).comp
      (D.comp (g.comp e))) (G.comp e) := by
  let R := rest (β • t) f g D
  have hr : ‖R‖ < 1 := by
    rw [show R = _ from Channel.rest_smul t f g D β,norm_smul,Real.norm_of_nonneg hβ]
    exact h.contract.trans_lt (by norm_num)
  let P := (β • t : X →L[ℝ] X).comp (f.comp (D.comp (g.comp e)))
  have hp : ((1 - R)⁻¹ʳ).comp P = e := by
    apply ContinuousLinearMap.ext
    intro w
    have h₀ : P w = e w - R (e w) := by
      change (β • t) (f (D (g (e w)))) = _
      rw [Channel.split,_root_.smul_apply,he]
    rw [ContinuousLinearMap.comp_apply,h₀]
    exact congrArg (fun L : X →L[ℝ] X => L (e w))
      (Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hr))
  let L : (X →L[ℝ] X) →L[ℝ] W →L[ℝ] Z :=
    (ContinuousLinearMap.compL ℝ W X Z G).comp ((ContinuousLinearMap.compL ℝ W X X).flip P)
  have hs := L.hasSum (hasSum_geom_series_inverse _ hr)
  change HasSum _ (G.comp (((1 - R)⁻¹ʳ).comp P)) at hs
  rw [hp] at hs
  refine hs.congr_fun fun n => ?_
  symm
  change G.comp ((R^n).comp P) = _
  rw [show R = _ from Channel.rest_smul t f g D β,smul_pow,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,pow_succ,mul_smul,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp]
  unfold P
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
