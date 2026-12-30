module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Block

/-! Conjugating any finite reading translates its digit set without
changing its depth or matrix norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit place data)
open Equator.Plane.Bridge (Row place_zero)
open Recovery.Plane.Cone.Position (slide offset2)

open Equator.Plane (block)
open Light.Plane (atom)
open Recovery.Plane.Cone.Position (entry entry_relabel block_map)
open Finset
open scoped Matrix.Norms.L2Operator

variable (β : Band) {s t u : Finset Bit}

set_option maxHeartbeats 900000 in
theorem unit_entry (hs : s ⊆ u) (ht : t ⊆ u) (hd : Disjoint s t) (he : s ∪ t = u)
    (x y : Row s) (a b : Row u) :
    ⟪atom (XY.freeState β) a,action β (Matrix.single x y 1) (atom (XY.freeState β) b)⟫_ℂ = entry (XY.freeState β) hs ht x y a b := by
  subst u
  exact single_entry β hd x y a b _
    (action_limit β (Matrix.single x y 1))

set_option maxHeartbeats 900000 in
theorem unit_transport (d : Sweep.Site) (x y : Row s) :
    action β (Matrix.single x y 1) = transport β (-d) *
      (action β (Matrix.single (relabel (slide d) s x) (relabel (slide d) s y) 1) *
        transport β d) := by
  apply Recovery.Plane.Cone.Position.ext (XY.freeState β) s
  intro t hd a b
  let e := slide d
  have hs : s ⊆ s ∪ t := subset_union_left
  have ht : t ⊆ s ∪ t := subset_union_right
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← transport_inner,transport_atom,transport_atom,
    unit_entry β hs ht hd rfl,unit_entry β
      (map_subset_map.mpr hs) (map_subset_map.mpr ht)
      ((disjoint_map e.toEmbedding).mpr hd) (map_union s t).symm]
  exact (entry_relabel e (invariant β d) hs ht x y a b).symm

theorem unit_slide (d : Sweep.Site) (x y : Row s) :
    transport β d * action β (Matrix.single x y 1) =
      action β (Matrix.single (relabel (slide d) s x) (relabel (slide d) s y) 1) *
        transport β d := by
  rw [unit_transport β d x y,← mul_assoc,transport_neg,one_mul]

set_option maxHeartbeats 900000 in
theorem action_slide (d : Sweep.Site) (M : Matrix (Row s) (Row s) ℂ) :
    transport β d * action β M =
      action β (Matrix.reindex (relabel (slide d) s) (relabel (slide d) s) M) *
        transport β d := by
  classical
  let e := relabel (slide d) s
  rw [action_sum β M,action_sum β (Matrix.reindex _ _ M)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp,sum_apply,smul_apply,map_sum,map_smul]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : Matrix.reindex e e M (e x) (e y) = M x y := by
    simp [Matrix.reindex_apply,Matrix.submatrix_apply]
  rw [hm]
  exact congrArg (fun A : Whole β →L[ℂ] Whole β => M x y • A v) (unit_slide β d x y)

attribute [local irreducible] Edge.digit

theorem digit_slide (d : Sweep.Site) (M : Matrix (Row s) (Row s) ℂ) :
    transport β d * Edge.digit β s M * transport β (-d) =
      Edge.digit β (s.map (slide d).toEmbedding)
        (Matrix.reindex (relabel (slide d) s) (relabel (slide d) s) M) := by
  change transport β d * action β M * transport β (-d) = action β _
  rw [action_slide,mul_assoc,transport_neg,mul_one]

private theorem fixed_of_eq {B : Finset Sweep.Site} {n : ℕ} {s : Finset Bit}
    (h : block n B = s) (M : Matrix (Row s) (Row s) ℂ) {K : ℝ} (hm : ‖M‖ ≤ K) :
    Edge.Fixed β B K (Edge.digit β s M) := by
  subst s
  exact ⟨n,M,hm,rfl⟩

/-- The translated digit operator is fixed on the translated spatial
block with the original matrix norm bound. -/
theorem shifted_block (d : Sweep.Site) {n : ℕ} {B : Finset Sweep.Site}
    (M : Matrix (Row (block n B)) (Row (block n B)) ℂ) {K : ℝ} (hm : ‖M‖ ≤ K) :
    Edge.Fixed β (B.map (Equiv.addLeft d).toEmbedding) K
      (Edge.digit β ((block n B).map (slide d).toEmbedding)
        (Matrix.reindex (relabel (slide d) (block n B)) (relabel (slide d) (block n B)) M)) := by
  refine fixed_of_eq β (block_map d n B) _ ?_
  rwa [Scaling.Equator.Contact.Outer.Multiply.norm_reindex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
