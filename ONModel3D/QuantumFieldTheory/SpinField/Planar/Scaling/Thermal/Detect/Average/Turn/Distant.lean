module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith

/-! Within a visit, every other active center has its entire current
and next record outside the parent, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Trial.Magnetic.Tag}

theorem remote (ha : a ∈ q.others) (hl : q.i ≤ (q.z a).val) :
    1024 * (t.extent q.i : ℝ) ≤ dist (q.center a) q.o := by
  obtain ⟨hne,hs⟩ := q.mem_others.mp ha
  have hd := q.sparse.apart q.i le_rfl q.i le_rfl
    (by
      rw [sub_self,abs_zero]
      exact div_nonneg (margin_pos t.resolution.growth.pos).le (by norm_num))
    a (mem_inter.mpr ⟨hs,(t.mem_alive ..).mpr hl⟩) q.b q.incoming hne
  rw [max_self] at hd
  exact (t.extent_short q.short q.i).trans hd

theorem remote_parent (ha : a ∈ q.others) (hl : q.i ≤ (q.z a).val) :
    Disjoint (move (q.center a) (box (2 * t.extent q.i))) (t.parent q.o q.i) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hb := (dist_triangle (q.center a) x q.o).trans (add_le_add
    ((dist_comm _ _).trans_le (Bridge.in_cube.mp hx))
    (Bridge.in_cube.mp (t.parent_cube q.o q.i hy)))
  have hr : 0 < (t.extent q.i : ℝ) :=
    Nat.cast_pos.mpr (radius_pos t.resolution.inner t.size.one (Past.height_nonneg t _))
  rw [Nat.cast_mul,Nat.cast_two] at hb
  linarith only [hr,hb,q.remote ha hl]

theorem remote_clear (ha : a ∈ q.others) (hl : q.i ≤ (q.z a).val)
    {M : Finset Site} (hm : M ⊆ move (q.center a) (box (t.extent q.i))) :
    Disjoint (halo M (64 * t.reopen q.i)) (t.parent q.o q.i) := by
  refine (q.remote_parent ha hl).mono_left (halo_cube hm ?_)
  have := (t.reopen_outer q.i).trans (t.outer_extent q.i)
  omega

theorem exact_clear : Disjoint (halo q.L (64 * t.reopen q.i)) (t.parent q.o q.i) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨y,hy',hd⟩ := mem_halo.mp hx
  obtain ⟨a,ha,h⟩ := q.mem_L.mp hy'
  obtain ⟨hu,hl⟩ := q.mem_active.mp ha
  have ht := (q.levels a).1.trans hl
  have he := q.remote_clear hu ht (M := t.wall (q.center a) (q.level a))
    ((t.wall_child _ _).trans ((t.child_cube _ _).trans
      (fun _ hx => Bridge.in_cube.mpr ((Bridge.in_cube.mp hx).trans (Nat.cast_le.mpr
        (radius_mono _ t.size.one (Past.height_mono t (q.levels a).2)))))))
  exact disjoint_left.mp he (mem_halo.mpr ⟨y,h,hd⟩) hy

theorem exact_outside : Disjoint q.L (t.parent q.o q.i) :=
  q.exact_clear.mono_left (self_halo _ _)

theorem parent_exclusion {M : Finset Site}
    (h : Disjoint (halo M (64 * t.reopen q.i)) (t.parent q.o q.i)) :
    t.Shield q.o q.i M := by
  have hw := t.inset_parent q.o q.i
  exact ⟨Or.inr (h.mono_right (union_subset hw (t.wall_child q.o (q.i+1)))),
    Or.inr (h.mono_right ((union_subset (t.chamber_inset q.active q.selected)
      q.bounded).trans hw))⟩

theorem exact_shield : t.Shield q.o q.i q.L := q.parent_exclusion q.exact_clear

theorem input_shield : t.Shield q.o q.i q.F := by
  have h : halo q.F (64 * t.reopen q.i) ⊆ t.chamber q.o q.i :=
    halo_mono (t.wall_child _ _) (by omega)
  exact ⟨Or.inl (h.trans (t.chamber_inset q.active q.selected)),Or.inl h⟩

theorem new_stop (ha : a ∈ q.stopped) (hl : q.i ≤ (q.z a).val) :
    Disjoint (halo (q.answer a).2.1 (64 * t.reopen q.i)) (t.parent q.o q.i) := by
  obtain ⟨he,hf⟩ := q.mem_stopped.mp ha
  have hi : (q.z a).val = q.i := by have := q.levels a; omega
  refine q.remote_clear he hl ?_
  change Trial.Relay.offset (q.center a) (t.length (q.z a).val) ⊆ _
  rw [hi]
  exact (Trial.Relay.offset_subset _ _).trans fun _ hx => Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hx).trans (Nat.cast_le.mpr
      ((t.radii q.active).2.1.le.trans (t.outer_extent q.i))))

theorem magnetic_shield (hj : j ∈ q.A) :
    t.Shield q.o q.i j.2.1 := by
  obtain ⟨a,ha,rfl⟩ := q.mem_A.mp hj
  rcases lt_or_ge (q.z a).val q.i with h|h
  · exact t.shield_early q.active (q.mem_others.mp (q.mem_stopped.mp ha).1).2 h q.o
  exact q.parent_exclusion (q.new_stop ha h)

theorem outer_split (hj : j ∈ q.A) {V : Finset Site} (h : j.2.1 ⊆ V) :
    j.2.1 ⊆ q.T ∨ j.2.1 ⊆ V \ q.T :=
  ((q.magnetic_shield hj).1.mono (self_halo _ _)).split h

theorem inner_split (hj : j ∈ q.A) {V : Finset Site} (h : j.2.1 ⊆ V) :
    j.2.1 ⊆ t.chamber q.o q.i ∨ j.2.1 ⊆ V \ t.chamber q.o q.i :=
  ((q.magnetic_shield hj).2.mono (self_halo _ _)).split h

end Visit

end

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old fresh)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U : Finset Site} (q : t.Visit U)
    {a : ↥(t.B U)} {j : Trial.Magnetic.Tag}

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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
