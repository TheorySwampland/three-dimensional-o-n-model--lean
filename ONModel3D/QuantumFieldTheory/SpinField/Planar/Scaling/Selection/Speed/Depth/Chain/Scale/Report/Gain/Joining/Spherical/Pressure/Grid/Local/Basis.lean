module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Affine
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite sums of single-cell directions preserve smoothness
under separate affine dependence. A basis of the low space suffices,
without expanding in coordinates of the target space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    {f : (I → U) → W} {D : (I → U) → (I → U) →L[ℝ] W}

open Filter
open scoped Topology

namespace Separate

theorem expansion (hf : Separate f) {J : Type} (p : J → I) (v : J → U)
    (t : J → (I → U) →L[ℝ] ℝ) (S : Finset J) (x : I → U) :
    ContDiff ℝ 3 (fun y => f (x + ∑ j ∈ S, t j y • (Pi.single (p j) (v j) : I → U))) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp only [sum_empty,add_zero]
    exact contDiff_const
  | @insert j S hj ih =>
    let w : I → U := Pi.single (p j) (v j)
    let tail := fun y => ∑ i ∈ S, t i y • (Pi.single (p i) (v i) : I → U)
    have he : (fun y => f (x + ∑ i ∈ insert j S, t i y • (Pi.single (p i) (v i) : I → U))) =
        fun y => f (x + tail y) + t j y • (f (x+w+tail y) - f (x+tail y)) := by
      funext y
      rw [sum_insert hj]
      change f (x + (t j y • w + tail y)) = _
      rw [add_comm (t j y • w),← add_assoc,add_right_comm x w]
      exact hf (x+tail y) (p j) (v j) (t j y)
    rw [he]
    exact (ih x).add ((t j).contDiff.smul ((ih (x+w)).sub (ih x)))

theorem smooth [FiniteDimensional ℝ U] (hf : Separate f) : ContDiff ℝ 3 f := by
  let b := Module.finBasis ℝ U
  let J := Fin (Module.finrank ℝ U)
  let t : I × J → (I → U) →L[ℝ] ℝ := fun j =>
    (b.coord j.2).toContinuousLinearMap.comp (ContinuousLinearMap.proj j.1)
  have he : (fun y => f (0 + ∑ j : I × J, t j y • (Pi.single j.1 (b j.2) : I → U))) = f := by
    funext y
    congr 1
    rw [zero_add,Fintype.sum_prod_type]
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_eq_same]
      exact b.sum_repr (y i)
    intro j _ hj
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_eq_of_ne hj.symm,smul_zero,sum_const_zero]
  exact he ▸ hf.expansion Prod.fst (fun j => b j.2) t univ 0

end Separate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
