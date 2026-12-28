module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Distant

/-! Only centers stopped at an earlier level can have a window
inside the active parent. Those windows occur among the previously
counted tags, with the tags unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Tag}

theorem past_stop (ha : a ∈ q.stopped) (he : (q.answer a).2.1 ⊆ q.T) :
    (q.z a).val < q.i := by
  by_contra! h
  obtain ⟨x,hx⟩ := Trial.Relay.offset_nonempty (q.center a) (t.length (q.z a).val)
  exact disjoint_left.mp (q.new_stop ha h) (self_halo _ _ hx)
    (t.inset_parent q.o q.i (he hx))

theorem past_center (ha : a ∈ q.stopped) (he : (q.answer a).2.1 ⊆ q.T) :
    q.center a ∈ t.parent q.o q.i := by
  have h := q.past_stop ha he
  have hs := (q.mem_others.mp (q.mem_stopped.mp ha).1).2
  obtain ⟨x,hx⟩ := Trial.Relay.offset_nonempty (q.center a) (t.length (q.z a).val)
  have hx' : x ∈ t.parent (q.center a) q.i := by
    refine t.covers q.active q.ω hs (Bridge.in_cube.mpr
      ((Bridge.in_cube.mp (Trial.Relay.offset_subset _ _ hx)).trans
        (Nat.cast_le.mpr ?_)))
    have h₁ := t.old_short h
    have h₂ := t.reopen_outer q.i
    omega
  have hm := (t.mesh_bound q.active).1
  exact (cell_iff hm).mp (((cell_iff hm).mpr hx').symm.trans
    ((cell_iff hm).mpr (t.inset_parent q.o q.i (he hx))))

theorem past_index (ha : a ∈ q.stopped) (he : (q.answer a).2.1 ⊆ q.T) :
    a ∈ t.past q.ω q.z q.i q.b := by
  obtain ⟨hne,hs⟩ := q.mem_others.mp (q.mem_stopped.mp ha).1
  have hc := Bridge.in_cube.mp (t.parent_cube q.o q.i (q.past_center ha he))
  have hl := radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (q.i+1))
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_inter.mpr ⟨hs,(t.mem_alive ..).mpr (Nat.zero_le _)⟩,hc.trans hl.2⟩,
      hne,q.past_stop ha he⟩

theorem recorded : q.interior ⊆ t.record U q.ω q.z (t.past q.ω q.z q.i q.b) := by
  intro j hj
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  obtain ⟨a,hs,rfl⟩ := q.mem_A.mp ha
  exact t.mem_record.mpr ⟨a,q.past_index hs hb,(q.past_stop hs hb).trans q.active,rfl⟩

theorem parent_room (hj : j ∈ q.interior) :
    halo j.2.1 (64 * t.reopen q.i) ⊆ q.T := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  rcases (q.magnetic_shield ha).1 with h|h
  · exact h
  obtain ⟨a,hs,rfl⟩ := q.mem_A.mp ha
  obtain ⟨x,hx⟩ := Trial.Relay.offset_nonempty (q.center a) (t.length (q.z a).val)
  exact (disjoint_left.mp h (self_halo _ _ hx) (mem_union_left _ (hb hx))).elim


theorem wall_room (hj : j ∈ q.interior) :
    halo j.2.1 (64 * t.reopen q.i) ⊆ q.T \ q.Q :=
  subset_sdiff.mpr ⟨q.parent_room hj,
    (t.shield_clear (q.magnetic_shield (mem_filter.mp hj).1)).mono_right subset_union_left⟩

theorem old_open (hj : j ∈ q.interior) {x : Site} (hx : x ∈ j.2.1) :
    move x (box (t.reopen q.i)) ⊆ q.T \ q.Q := by
  intro y hy
  apply q.wall_room hj
  exact mem_halo.mpr ⟨x,hx,(Bridge.in_cube.mp hy).trans
    (Nat.cast_le.mpr (by omega))⟩

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
