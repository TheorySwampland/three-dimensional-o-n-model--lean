module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix.Action

/-! A fixed matrix unit is conjugated by relabeling both rows under spatial translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit place block)
open Scaling.Equator.Plane.Bridge (Row Config place_zero)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom)
open Sheet.Mirror.MatrixAction (action action_limit)
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace

attribute [local irreducible] action

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {s t u : Finset Bit}

open Finset

theorem unit_entry (hs : s ⊆ u) (ht : t ⊆ u) (hd : Disjoint s t) (he : s ∪ t = u)
    (x y : Row s) (a b : Row u) :
    ⟪atom ν a,action hν (Matrix.single x y 1) (atom ν b)⟫ = entry ν hs ht x y a b := by
  subst u
  exact Sheet.Mirror.single_entry hν hd x y a b _
    (action_limit hν (Matrix.single x y 1))

theorem unit_transport (d : Sweep.Site) (x y : Row s) :
    action hν (Matrix.single x y 1) = transport hν (-d) *
      (action hν (Matrix.single (relabel (slide d) s x) (relabel (slide d) s y) 1) *
        transport hν d) := by
  apply ext ν s
  intro t hd a b
  let e := slide d
  have hs : s ⊆ s ∪ t := subset_union_left
  have ht : t ⊆ s ∪ t := subset_union_right
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← transport_inner,transport_atom,transport_atom,
    unit_entry hν hs ht hd rfl,unit_entry hν
      (map_subset_map.mpr hs) (map_subset_map.mpr ht)
      ((disjoint_map e.toEmbedding).mpr hd) (map_union s t).symm]
  exact (entry_relabel e (invariant hν d) hs ht x y a b).symm

theorem unit_slide (d : Sweep.Site) (x y : Row s) :
    transport hν d * action hν (Matrix.single x y 1) =
      action hν (Matrix.single (relabel (slide d) s x) (relabel (slide d) s y) 1) *
        transport hν d := by
  rw [unit_transport hν d x y,← mul_assoc,transport_neg,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
