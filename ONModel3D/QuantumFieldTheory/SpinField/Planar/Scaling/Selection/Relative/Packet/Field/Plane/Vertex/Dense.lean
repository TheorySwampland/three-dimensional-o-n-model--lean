module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Outer.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Definition

/-! A magnetic point word admits simultaneous approximants from
the two sides of every centered sphere. The two radial values of
each such pair agree exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Stress.Shear.Net.Window (placed_total interior_of_valid radial_eq)
open Stress.Multiple.Expansion.Window (Block approximate)
open Stress.Insertion.Radial (vector vector_eq_state)
open Stress.Fixed.Construction.Visible.Volume (dense_point)

def atom (Q : FieldLaw 2) (Δ : ℝ) (a : Atom) := radial (normalizedKernel Q) Δ a.val

def inside (R : Spacing) (a : Atom) : Radial.interior Q 0 R :=
  ⟨Stress.Shear.Net.Window.placed s.regular.products Δ 0 R a, by
    rw [Radial.interior,placed_total s.regular s.moments Δ]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))⟩

def outside (R : Spacing) (a : Atom) : Radial.exterior s 0 R :=
  ⟨reflected s.regular.products Δ 0 R a,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))⟩

theorem read_inside (R : Spacing) (a : Atom) :
    Radial.inward s 0 R (inside s R a) = atom (Q := Q) (Δ := Δ) a :=
  Radial.inward_single s 0 R (inside s R a) a rfl

theorem read_outside (R : Spacing) (a : Atom) :
    Radial.outward s 0 R (outside s R a) = atom (Q := Q) (Δ := Δ) a :=
  Low.Window.Outer.outward_single s R (outside s R a) a rfl

include s in
theorem total {U : Submodule ℝ (space Q Δ)} (hc : IsClosed (U : Set (space Q Δ)))
    (h : ∀ a : Atom, atom Q Δ a ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  let G := magneticExtension (normalizedKernel Q)
  have ht : Submodule.span ℝ (Set.range (vector G Δ)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [vector_eq_state]
    apply hc.closure_eq.subset
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨f,hf,he⟩ := approximate s.geometry.conformal a.label a.good hε
    let b : Atom := ⟨Block.mk a.length a.label f,interior_of_valid hf⟩
    refine ⟨_,h b,?_⟩
    rw [dist_comm,atom,radial_eq s.geometry.conformal (show b.val.valid from hf)]
    exact he
  exact closure_minimal (show (Submodule.span ℝ (Set.range (vector G Δ)) : Set (space Q Δ)) ⊆
    (U : Set (space Q Δ)) from fun _ hx => ht hx) hc (dense_point G Δ x)

include s in
theorem ext {x y : space Q Δ}
    (h : ∀ a : Atom, ⟪x,atom Q Δ a⟫ = ⟪y,atom Q Δ a⟫) : x = y := by
  let U := (innerSL ℝ (x-y)).ker
  have hu : U = ⊤ := total s (innerSL ℝ (x-y)).isClosed_ker fun a => by
    change ⟪x-y,atom Q Δ a⟫ = 0
    rw [inner_sub_left,h,sub_self]
  have he : x-y ∈ U := by rw [hu]; exact Submodule.mem_top
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
