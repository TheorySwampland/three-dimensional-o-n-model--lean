module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Span
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import Mathlib.Tactic.Positivity

/-! A uniform diagonal displacement estimate on the entire infinite lattice plane.
The cylinder-dependent constants disappear by taking high powers of one normal operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Whole forward atom atom_ae)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config area hit agree measurable_hit)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

theorem forward_self : IsSelfAdjoint (forward hν) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (Light.Plane.forward_adjoint hν)

/-- Only one positive lattice gap is needed. No compactness of the
whole-plane transfer is used. -/
theorem diagonal (i : Fin 2) (L : ℕ) (hL : 0 < L) :
    ‖(1 - (forward hν)^2 * (U hν i)^2) * (forward hν)^(2*(8*L))‖ ≤
      4096 / ((L:ℝ)+1) := by
  have ha := forward_self hν
  have hu := unitary_left hν i
  have hu' := unitary_right hν i
  have hc := forward_commute hν i
  apply normal_bound_of_span (diagonal_normal ha hu hu' hc (8*L)) (by positivity)
    (Light.Plane.atom_dense ν)
  rintro _ ⟨s,x,rfl⟩
  obtain ⟨C,hC,ht⟩ := correlation_bounds (NonGaussian.Threshold.reflected hν).1
    (area s).finite_toSet (realAtom_test x) (realAtom_depends x) i L hL
  refine ⟨C, ?_⟩
  filter_upwards [ht] with m hm
  rw [diagonal_moments ha hu hu' hc,moments_atom]
  exact (le_abs_self _).trans (Mixed.equal _ m L hC hm.1 hm.2.1 hm.2.2 0 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
