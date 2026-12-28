module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Palm

/-! A grid wide enough to contain the unit cell in its centered
parallelepiped places at most one label in each lattice cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Foundation

namespace Frame

variable (L : Frame)

def Wide : Prop := ∀ x ∈ cell, L.symm x ∈ cell

def cellLabels (ω : Point 2) (u : Site) : Finset Site :=
  let i := -carry L u ω
  if nearest (position L ω i) = u then {i} else ∅

variable {L}

theorem Wide.label_eq (h : L.Wide) {ω : Point 2} {i u : Site}
    (hi : nearest (position L ω i) = u) : i = -carry L u ω := by
  have hx : position L ω i - embed u ∈ cell := by
    rw [← hi]
    exact phase_mem _
  have hm := nearest_zero_iff.mpr (h _ hx)
  rw [map_sub, position, L.symm_apply_apply,
    show ω + embed i - L.symm (embed u) = (ω - L.symm (embed u)) + embed i by abel,
    nearest_add] at hm
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hm)

theorem Wide.mem_labels (h : L.Wide) {ω : Point 2} {u i : Site} :
    i ∈ L.cellLabels ω u ↔ nearest (position L ω i) = u := by
  unfold cellLabels
  dsimp only
  split
  · rename_i he
    rw [Finset.mem_singleton]
    exact ⟨fun hi => hi.symm ▸ he,h.label_eq⟩
  · rename_i he
    exact ⟨fun hi => (Finset.notMem_empty i hi).elim,fun hi =>
      (he ((h.label_eq hi) ▸ hi)).elim⟩

theorem Wide.labels_move (h : L.Wide) (u x : Site) (ω : Point 2) :
    L.cellLabels (L.move u ω) (x-u) = (L.cellLabels ω x).map (L.labels u ω).toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := (L.labels u ω).surjective i
  refine Iff.trans ?_ (Finset.mem_map' (L.labels u ω).toEmbedding (a := j)).symm
  rw [h.mem_labels, h.mem_labels, nearest_move, sub_left_inj]

theorem Wide.disjoint (h : L.Wide) (ω : Point 2) :
    Pairwise fun u v => Disjoint (L.cellLabels ω u) (L.cellLabels ω v) := by
  intro u v huv
  exact Finset.disjoint_left.mpr fun i hi hj =>
    huv ((h.mem_labels.mp hi).symm.trans (h.mem_labels.mp hj))

theorem measurable_position (L : Frame) :
    Measurable (fun p : Point 2 × Site => position L p.1 p.2) :=
  L.toLinearMap.continuous_on_pi.measurable.comp
    (measurable_fst.add ((measurable_of_countable embed).comp measurable_snd))

theorem Wide.measurable_hits (h : L.Wide) (u : Site) :
    MeasurableSet (hits fun ω => L.cellLabels ω u) := by
  have he : hits (fun ω => L.cellLabels ω u) =
      (fun p : Point 2 × Site => nearest (position L p.1 p.2)) ⁻¹' {u} := by
    ext p
    exact h.mem_labels
  rw [he]
  exact (measurable_nearest.comp (measurable_position L)) (measurableSet_singleton u)

open scoped Classical in
theorem origin (L : Frame) {ω : Point 2} (hω : ω ∈ cell) :
    L.cellLabels ω 0 = if L ω ∈ cell then {0} else ∅ := by
  classical
  have he : carry L 0 ω = 0 := by
    rw [carry,map_zero,map_zero,sub_zero,nearest_zero_iff]
    exact hω
  simp only [cellLabels,he,neg_zero,position,map_zero,add_zero,nearest_zero_iff]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
