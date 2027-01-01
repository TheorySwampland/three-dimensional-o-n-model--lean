module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Direction
import Mathlib.Tactic.Ring

/-! The velocity and scale of an inverse short motion give
exactly the three physical special generators in the Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Transport (Velocity)
open Equator.Quiet.Profile.Transport.Ward (special special_value special_weight)

def scale (c y : Point 2) := 2 * (c ⬝ᵥ y)

def speed (c y : Point 2) := scale c y • y - sqLength y • c

theorem speed_eq (c y : Point 2) :
    speed c y = ∑ i, c i • (special i).value y := by
  funext j
  simp only [speed,scale,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    special_value,Velocity.quadratic,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sqLength,dotProduct,sq]
  rw [Finset.mul_sum,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  exact mul_comm ..

theorem scale_eq (c y : Point 2) :
    scale c y = ∑ i, c i * (special i).weight y := by
  rw [scale,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [special_weight]; ring

theorem denom_deriv (c y : Point 2) :
    HasDerivAt (fun v : ℝ => specialDenom ((-v) • c) y) (scale c y) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).neg
  have h₁ := ((hd.mul_const (c ⬝ᵥ y)).const_mul 2).const_sub 1
  have h₂ := ((hd.pow 2).mul_const (sqLength c)).mul_const (sqLength y)
  simp only [specialDenom,smul_dotProduct,smul_eq_mul,sqLength_smul]
  simpa [scale] using! (h₁.add h₂)

theorem inverse_deriv (c y : Point 2) :
    HasDerivAt (fun v : ℝ => specialMap ((-v) • c) y) (-speed c y) 0 := by
  have he : specialDenom ((-(0:ℝ)) • c) y = 1 := by simp [specialDenom,sqLength]
  have h₁ := (denom_deriv c y).inv (by rw [he]; exact one_ne_zero)
  have h₂ := ((((hasDerivAt_id' (0:ℝ)).neg.smul_const c).const_smul (sqLength y))).const_sub y
  refine (h₁.smul h₂).congr_deriv ?_
  simp [specialDenom,speed,Pi.inv_apply,Pi.smul_apply,Pi.neg_apply,sqLength,sub_eq_add_neg,add_comm]

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
