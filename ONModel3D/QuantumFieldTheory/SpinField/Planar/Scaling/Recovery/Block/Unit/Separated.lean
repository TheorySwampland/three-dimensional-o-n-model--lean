module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle
import Mathlib.Topology.MetricSpace.Thickening

/-! A rectangular domain and any set with disjoint closures have
a uniform positive physical separation. For an exterior domain the
other closed set lies in the bounded omitted rectangle. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation Metric

def Rectangular (D : Set (Point 2)) : Prop :=
  ∃ u v : Point 2, (∀ j, u j < v j) ∧
    (D = Placement.inside u v ∨ D = Placement.outside u v)

variable {D E : Set (Point 2)} {a : ℕ → Spacing} {u v : Point 2} {δ : ℝ}

theorem Rectangular.open_set (h : Rectangular D) : IsOpen D := by
  obtain ⟨u,v,_,hd⟩ := h
  have hp : Continuous (fun x : Point 2 => (x,u,v)) := continuous_id.prodMk continuous_const
  rcases hd with rfl|rfl
  · exact Placement.inside_open.preimage hp
  · exact Placement.outside_open.preimage hp

theorem compact_inside (u v : Point 2) : IsCompact (closure (Placement.inside u v)) := by
  apply (isCompact_Icc (a := u) (b := v)).of_isClosed_subset isClosed_closure
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

theorem compact_away (h : Disjoint (closure (Placement.outside u v)) (closure E)) :
    IsCompact (closure E) := by
  apply (isCompact_Icc (a := u) (b := v)).of_isClosed_subset isClosed_closure
  intro y hy
  have he : y ∉ Placement.outside u v :=
    fun hh => Set.disjoint_left.mp h (subset_closure hh) hy
  exact ⟨fun j => le_of_not_gt (fun hj => he ⟨j,.inl hj⟩),
    fun j => le_of_not_gt (fun hj => he ⟨j,.inr hj⟩)⟩


theorem positive_gap (hc : IsCompact (closure D)) (h : Disjoint (closure D) (closure E)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ D, ∀ y ∈ E, d ≤ dist x y := by
  have he : closure D ⊆ (closure E)ᶜ := fun _ hx hy => Set.disjoint_left.mp h hx hy
  obtain ⟨d,hd,hb⟩ := hc.exists_cthickening_subset_open isClosed_closure.isOpen_compl he
  refine ⟨d,hd,fun x hx y hy => le_of_not_gt (fun hlt => ?_)⟩
  exact hb (mem_cthickening_of_dist_le _ _ _ _ (subset_closure hx)
    ((dist_comm y x).trans_le hlt.le)) (subset_closure hy)

theorem Rectangular.separated (h : Rectangular D)
    (hd : Disjoint (closure D) (closure E)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ D, ∀ y ∈ E, d ≤ dist x y := by
  obtain ⟨u,v,_,rfl|rfl⟩ := h
  · exact positive_gap (compact_inside u v) hd
  obtain ⟨d,hp,hg⟩ := positive_gap (compact_away hd) hd.symm
  exact ⟨d,hp,fun x hx y hy => (hg y hy x hx).trans_eq (dist_comm ..)⟩

theorem Rectangular.physical (h : Rectangular D) (ha : Vanishing a) (hδ : 0 < δ)
    (hg : ∀ x ∈ D, ∀ y ∈ E, δ ≤ dist x y) :
    Distance.Gap (fun i => location (a i) ⁻¹' D) (fun i => location (a i) ⁻¹' E) := by
  obtain ⟨u,v,hw,rfl|rfl⟩ := h
  · exact physical_inner ha hw hδ hg
  exact physical_outer ha hw hδ hg

theorem Rectangular.gap (h : Rectangular D) (ha : Vanishing a)
    (hd : Disjoint (closure D) (closure E)) :
    Distance.Gap (fun i => location (a i) ⁻¹' D) (fun i => location (a i) ⁻¹' E) := by
  obtain ⟨δ,hδ,hg⟩ := h.separated hd
  exact h.physical ha hδ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
