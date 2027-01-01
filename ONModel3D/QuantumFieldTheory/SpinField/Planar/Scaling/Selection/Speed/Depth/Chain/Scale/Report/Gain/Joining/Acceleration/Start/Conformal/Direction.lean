module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Domain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Directional derivatives of the coordinate change and the logarithmic scale at an arbitrary parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open UniqueCFT UniqueCFT.Rigidity UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (Config place separation)
open QFTInfra.Foundation (Point)

variable {ι E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {K : Kernel ι E V} {x : Config ι} {b : Point 2}

def generator (y : Point 2) : Velocity := ⟨0,-y⟩

variable {z : Point 2}

theorem denom_deriv (hb : 0 < specialDenom b z) (y : Point 2) :
    HasDerivAt (fun t : ℝ => specialDenom (b+t • y) z)
      (-(generator y).scale (specialMap b z) * specialDenom b z) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have h := (((ht.mul_const (y ⬝ᵥ z)).const_add (b ⬝ᵥ z)).const_mul 2).const_sub 1
  have h' := (((ht.mul_const (2*(y ⬝ᵥ b))).const_add (sqLength b)).add
    ((ht.pow 2).mul_const (sqLength y))).mul_const (sqLength z)
  refine ((h.add h').congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  · simp only [generator,Velocity.scale,specialMap,neg_dotProduct,dotProduct_smul,
      dotProduct_sub,smul_eq_mul,Nat.cast_ofNat]
    field_simp
    ring
  · simp only [specialDenom,sqLength,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,dotProduct_comm b y,Pi.add_apply,Pi.pow_apply]
    ring

theorem scale_deriv (hb : 0 < specialDenom b z) (y : Point 2) :
    HasDerivAt (fun t : ℝ => Real.log (specialDenom (b+t • y) z))
      (-(generator y).scale (specialMap b z)) 0 := by
  have h := (denom_deriv hb y).log (by simpa using hb.ne')
  simpa only [zero_smul,add_zero,mul_div_cancel_right₀ _ hb.ne'] using h

theorem map_deriv (hb : 0 < specialDenom b z) (y : Point 2) :
    HasDerivAt (fun t : ℝ => specialMap (b+t • y) z)
      ((generator y).field (specialMap b z)) 0 := by
  have hd := (denom_deriv hb y).inv (by simpa using hb.ne')
  have hn := (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add b).const_smul (sqLength z)
  apply (hd.smul (hn.const_sub z)).congr_deriv
  rw [Velocity.field,← sqLength,sqLength_specialMap hb]
  funext i
  simp only [Pi.inv_apply,one_smul,zero_smul,add_zero,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,
    Pi.sub_apply,smul_eq_mul,specialMap,generator]
  field_simp
  ring

theorem moved_deriv (hb : b ∈ domain x) (y : Point 2) :
    HasDerivAt (fun t : ℝ => moved x (b+t • y)) ((generator y).motion (moved x b)) 0 :=
  hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp (map_deriv (hb i.1) y)) i.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
