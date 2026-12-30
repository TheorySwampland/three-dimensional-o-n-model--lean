module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution

/-! A retained magnetic window lies on just one side of either screen,
even after thickening it by the radius needed for the restoration
step, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry

variable {A B V Z D : Finset Site}

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {i : ℕ} {o : Site} {ω : t.Ω U} {a b : ↥(t.B U)}

theorem sibling (i : ℕ) (o y : Site) :
    t.parent y i = t.parent o i ∨ Disjoint (t.parent y i) (t.parent o i) := by
  have hm : 0 < t.mesh i := period_pos t.size.positive _ _
  by_cases h : cell (t.mesh i) y = cell (t.mesh i) o
  · left
    rw [parent,parent,h]
  exact Or.inr (disjoint_left.mpr fun x hx hx' =>
    h (((cell_iff hm).mpr hx).symm.trans ((cell_iff hm).mpr hx')))

theorem outer_side (hi : i < t.f) (ha : a ∈ t.selected ω) (o : Site) :
    OneSide (move (location t.r ω a) (box (65 * t.reopen i)))
      (t.inset o i) (t.wall o (i+1)) := by
  have h := t.covers hi ω ha
  have hm := t.reopen_outer i
  rcases t.sibling i o (location t.r ω a) with he | hd
  · left
    rw [he] at h
    exact inset_cube h (by have := (t.radii hi).2.1; omega)
  right
  refine hd.mono (Subset.trans ?_ h)
    (union_subset (t.inset_parent o i) (t.wall_child o (i+1)))
  exact fun _ hx => Bridge.in_cube.mpr
    ((Bridge.in_cube.mp hx).trans (Nat.cast_le.mpr (by omega)))

theorem inner_side (hi : i+1 < t.f) (ha : a ∈ t.selected ω) (o : Site) :
    OneSide (move (location t.r ω a) (box (65 * t.reopen (i+1))))
      (t.chamber o (i+1)) (t.innerWall o (i+1)) := by
  have h := t.covers (Nat.lt_of_succ_lt hi) ω ha
  have hm : 1024 * t.reopen (i+1) ≤ t.outerRadius i := by
    have he := t.reopen_bound (i+1)
    rw [Past.height_succ t] at he
    exact he
  have hp := (t.radii (Nat.lt_of_succ_lt hi)).2.1
  rcases t.sibling i o (location t.r ω a) with he | hd
  · left
    exact (Subset.trans (fun _ hx => Bridge.in_cube.mpr
      ((Bridge.in_cube.mp hx).trans (Nat.cast_le.mpr (by omega)))) h).trans
        (he.subset.trans (self_halo _ _))

  right
  refine disjoint_left.mpr fun x hx hm' => ?_
  have hu : x ∈ halo (t.child o (i+1)) (128 * t.reopen (i+1)+1) :=
    (union_subset (halo_mono (Subset.refl _) (Nat.le_succ _)) sdiff_subset) hm'
  obtain ⟨y,hy,hy'⟩ := mem_halo.mp hu
  have hyx : dist y (location t.r ω a) ≤ ↑(2 * t.outerRadius i : ℕ) :=
    (dist_triangle y x _).trans ((add_le_add ((dist_comm y x).trans_le hy')
      (Bridge.in_cube.mp hx)).trans
        (by exact_mod_cast (show (128 * t.reopen (i+1)+1) + 65 * t.reopen (i+1) ≤
          2 * t.outerRadius i by omega)))
  exact disjoint_left.mp hd (h (Bridge.in_cube.mpr hyx)) hy

theorem inner_clear (o : Site) (i : ℕ) :
    Disjoint (t.chamber o i) (t.innerWall o i) :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

theorem outer_clear (o : Site) (i : ℕ) :
    Disjoint (t.inset o i) (t.wall o (i+1)) :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

def Shield (o : Site) (i : ℕ) (A : Finset Site) : Prop :=
  OneSide (halo A (64 * t.reopen i)) (t.inset o i) (t.wall o (i+1)) ∧
    OneSide (halo A (64 * t.reopen i)) (t.chamber o i) (t.innerWall o i)

theorem shield_early (hi : i < t.f) (ha : a ∈ t.selected ω)
    {j : ℕ} (hj : j < i) (o : Site) :
    t.Shield o i (t.tag U ω a j).2.1 := by
  have hs := halo_cube (Trial.Relay.offset_subset (location t.r ω a) (t.length j))
    (by have := t.old_short hj; omega :
      t.length j + 64 * t.reopen i ≤ 65 * t.reopen i)
  cases i with
  | zero => omega
  | succ i => exact ⟨(t.outer_side hi ha o).mono hs,(t.inner_side hi ha o).mono hs⟩

theorem shield_clear (h : t.Shield o i A) :
    Disjoint (halo A (64 * t.reopen i))
      (t.innerWall o i ∪ t.wall o (i+1)) :=
  disjoint_union_right.mpr ⟨h.2.avoid (t.inner_clear o i),h.1.avoid (t.outer_clear o i)⟩

theorem shield_restoration (hr : 1024*N^t.σ ≤ t.r) (h : t.Shield o i A)
    {x : Site} (hx : x ∈ t.withdraw o i) :
    Disjoint A (move x (box (t.reopen i + 1))) := by
  obtain ⟨y,hy,hd⟩ := mem_halo.mp hx
  refine disjoint_left.mpr fun z hz hz' => disjoint_left.mp (t.shield_clear h) ?_ hy
  exact mem_halo.mpr ⟨z,hz,(dist_triangle y x z).trans
    ((add_le_add ((dist_comm y x).trans_le hd) ((dist_comm x z).trans_le
      (Bridge.in_cube.mp hz'))).trans (by exact_mod_cast (show
        16*t.reopen i + (t.reopen i + 1) ≤ 64*t.reopen i by
          have := t.reopen_pos hr i
          omega)))⟩

end

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry

open Trial.Magnetic (Tag old labels fresh localH)
open Trial.Substitute (Comparison Generated remain Screen Frame Background Setting)
open LayerBridge.Surface (InRegion)

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid β ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

theorem reference_width :
    1024 * t.outerRadius q.i ≤ t.extent q.i := by
  have hx : 0 ≤ t.height q.i + step t.J - t.σ :=
    sub_nonneg.mpr (t.layer_bound _ (t.layer_mem q.active)).1
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat,Past.height_succ t]
  exact (mul_le_mul_of_nonneg_left
    (radius_bound t.resolution.inner t.size.one hx).2 (by norm_num : (0:ℝ) ≤ 1024)).trans
      (t.magnify (sub_add_cancel ..).le)

theorem reference_inside (hw : 1/g.width ≤ N^t.β) :
    move q.o (box (128 * t.outerRadius q.i)) ⊆ t.W g J := by
  refine Subset.trans ?_ (Geometry.support t.size.positive t.size.side_pos
    (t.size.width g.width_pos hw) t.size.block_fits q.ω q.b)
  intro x hx
  have ha := q.reference_width
  have hb := t.extent_limit q.active
  unfold w at hb
  exact Bridge.in_cube.mpr ((Bridge.in_cube.mp hx).trans (Nat.cast_le.mpr (by omega)))

theorem reference_neighbors :
    neighborhood (move q.o (box (t.outerRadius q.i))) ⊆ q.T := by
  have ha := q.trial_short
  have hb := q.trial_long
  have hc := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t q.i)
  exact (neighborhood_cube q.o _).trans (inset_cube
    (t.covers q.active q.ω q.selected) (by omega))

end Visit

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
