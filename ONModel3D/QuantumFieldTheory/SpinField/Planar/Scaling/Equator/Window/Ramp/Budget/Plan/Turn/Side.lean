module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Trim

/-! A retained magnetic window lies on just one side of either
screen, even after thickening it by the radius needed for the
restoration step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry

def OneSide (A V Z : Finset Site) : Prop :=
  A ⊆ V ∨ Disjoint A (V ∪ Z)

variable {A B V Z D : Finset Site}

theorem OneSide.mono (h : OneSide A V Z) (hb : B ⊆ A) : OneSide B V Z :=
  h.imp (fun h => hb.trans h) (fun h => h.mono_left hb)

theorem OneSide.avoid (h : OneSide A V Z) (hd : Disjoint V Z) : Disjoint A Z :=
  h.elim (fun h => hd.mono_left h) (fun h => h.mono_right subset_union_right)

theorem OneSide.split (h : OneSide A V Z) (ha : A ⊆ D) :
    A ⊆ V ∨ A ⊆ D \ V :=
  h.imp id (fun h => subset_sdiff.mpr ⟨ha,h.mono_right subset_union_left⟩)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
