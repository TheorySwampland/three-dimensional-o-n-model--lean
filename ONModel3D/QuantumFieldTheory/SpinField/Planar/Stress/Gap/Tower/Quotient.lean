module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Finite
public import Mathlib.LinearAlgebra.Projection

/-!
# Realization of the separated quotient inside the lattice span

A linear section of the quotient keeps a common family of actual
lattice representatives for every degree. Both the limiting plane
form and the degree of a representative are unchanged by projection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open Grading

namespace System

variable (P : System ν z n E) {x y : E}

theorem plane_eq (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hu : 0 < u) (he : x - y ∈ P.null) (w : E) : P.plane u x w = P.plane u y w := by
  have h := P.plane_of_null ht hn hu (P.mem_null.mp he) w
  rw [map_sub, LinearMap.sub_apply] at h
  exact sub_eq_zero.mp h

/-- Choose one linear section for every degree and every height. -/
def carrier : Submodule ℝ E := Classical.choose P.null.exists_isCompl

theorem complement : IsCompl P.carrier P.null :=
  (Classical.choose_spec P.null.exists_isCompl).symm

def quotient : System ν z n P.carrier := P.restrict P.carrier

def project : E →ₗ[ℝ] P.carrier := P.carrier.projectionOnto P.null P.complement

theorem sub_project (x : E) : x - (P.project x : E) ∈ P.null :=
  Submodule.sub_projection_mem P.complement x

theorem project_null (x : E) :
    ((P.source x).sub (P.quotient.source (P.project x))).Null :=
  P.sub_null.mp (P.sub_project x)

theorem project_eq_zero : P.project x = 0 ↔ (P.source x).Null :=
  Submodule.projectionOnto_apply_eq_zero_iff P.complement

theorem project_val (w : P.carrier) : P.project w = w :=
  Submodule.projectionOnto_apply_left P.complement w

theorem project_degree : P.project x ∈ P.quotient.space p ↔ x ∈ P.space p :=
  (P.mem_iff (P.sub_project x)).symm

theorem project_plane (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hu : 0 < u) (x y : E) :
    P.quotient.plane u (P.project x) (P.project y) = P.plane u x y := by
  rw [quotient, restrict_plane, ← P.plane_eq ht hn hu (P.sub_project x),
    P.plane_symm u x, ← P.plane_eq ht hn hu (P.sub_project y), P.plane_symm]

theorem quotient_positive (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (u : ℝ) (hu : 0 < u) : Positive (P.quotient.plane u) :=
  P.quotient.positive ht hn (P.restrict_separated P.complement.disjoint) u hu

theorem quotient_finite (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (p : ℝ) :
    FiniteDimensional ℝ (P.quotient.space p) :=
  (P.quotient.model p).finite P.free ht hn (P.quotient_positive ht hn 1 one_pos)

theorem quotient_lower (hn : Tendsto n atTop atTop)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a) (hp : p ≤ 2) :
    P.quotient.space p = ⊥ := by
  refine le_bot_iff.mp fun x hx => P.restrict_separated P.complement.disjoint x ?_
  exact (P.quotient.invisible x).null_of_le hn hx hp hv h4 ha

end System

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
