module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane
import Mathlib.Tactic.Abel

/-! An orthogonal change of the free vector index rotates the three components along with their original values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


open Stress (Tensor)
open Stress.Insertion.Radial (planeFrame)
open scoped Matrix

def carry (B : Tensor) (R : Module.End ℝ E) : Module.End ℝ (Space E) where
  toFun v := WithLp.toLp 2 fun a => ∑ b, B a b • R (v b)
  map_add' u v := by
    apply PiLp.ext
    intro a
    simp only [PiLp.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' r u := by
    apply PiLp.ext
    intro a
    simp only [PiLp.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem carry_apply (B : Tensor) (R : Module.End ℝ E) (v : Space E) (a : Fin 3) :
    carry B R v a = ∑ b, B a b • R (v b) := rfl

theorem carry_one (R : Module.End ℝ E) (hr : ∀ x, R x = x) (v : Space E) :
    carry 1 R v = v := by
  apply PiLp.ext
  intro a
  simp [carry_apply,hr,Matrix.one_apply,ite_smul]

theorem carry_linear (B : Tensor) (R : Module.End ℝ E) (v : Space E)
    (x : QFTInfra.Foundation.Point 2) (hB : B.transpose * B = 1) :
    (∑ i, (B.mulVec x i) • carry B R v i) = R (∑ j, x j • v j) := by
  have he : B.transpose.mulVec (B.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec,hB,Matrix.one_mulVec]
  simp only [carry_apply,Finset.smul_sum,map_sum,map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = B.transpose.mulVec (B.mulVec x) j • R (v j) := by
      rw [Matrix.mulVec,dotProduct,Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.transpose_apply,mul_smul,smul_comm]
    _ = _ := by rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
