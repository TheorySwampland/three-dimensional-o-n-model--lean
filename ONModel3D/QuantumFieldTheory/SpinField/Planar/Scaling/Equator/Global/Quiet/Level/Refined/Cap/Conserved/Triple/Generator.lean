module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Frame
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! The plane rotation of a vector-valued triple differentiates to the coupled generator with the same sign as the radial action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


open Stress (Tensor)
open Stress.Insertion.Radial (planeFrame)

theorem matrix_deriv (i j k l : Fin 3) :
    HasDerivAt (fun t : ℝ => planeFrame i j (-t) k l)
      ((if k = j ∧ l = i then (1:ℝ) else 0) - (if k = i ∧ l = j then 1 else 0)) 0 := by
  let p := (Matrix.single i i 1 + Matrix.single j j 1 : Tensor) k l
  let q := (Matrix.single i j 1 - Matrix.single j i 1 : Tensor) k l
  have hd := (hasDerivAt_id' (0:ℝ)).neg
  have hh := ((hasDerivAt_const (0:ℝ) ((1:Tensor) k l)).fun_add
    ((hd.cos.sub_const 1).mul_const p)).fun_add (hd.sin.mul_const q)
  change HasDerivAt (fun t => (1:Tensor) k l + (Real.cos (-t)-1)*p + Real.sin (-t)*q) _ 0
  simpa [q,Matrix.single_apply,eq_comm] using hh

theorem carry_deriv (a b : Fin 3) (R : ℝ → Module.End ℝ E) (J : Module.End ℝ E)
    (hr : ∀ x, R 0 x = x) (hd : ∀ x, HasDerivAt (fun t => R t x) (J x) 0) (v : Space E) :
    HasDerivAt (fun t => carry (planeFrame a b (-t)) (R t) v) (generator J a b v) 0 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => E)).symm.toContinuousLinearMap
  let f := fun (t : ℝ) (i : Fin 3) => ∑ j, planeFrame a b (-t) i j • R t (v j)
  have hf : HasDerivAt f (WithLp.ofLp (generator J a b v)) 0 := by
    refine hasDerivAt_pi.mpr fun k => ?_
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (matrix_deriv a b k i).smul (hd (v i)))
    have hi : planeFrame a b (-0) = 1 := by simp [planeFrame]
    refine h.congr_deriv ?_
    simp only [hi,hr,Matrix.one_apply,sub_smul,ite_smul,one_smul,zero_smul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,generator_apply]
    simp [ite_and,Finset.sum_ite_irrel]
    abel
  exact L.hasFDerivAt.comp_hasDerivAt 0 hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
