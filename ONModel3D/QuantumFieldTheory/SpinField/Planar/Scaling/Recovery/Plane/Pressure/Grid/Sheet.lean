module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A window lifts to disjoint patches on the doubled torus.
The retained bonds in each lifted chart have the same lattice labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid

open Finset StatisticalMechanics PhaseDiagram
open Threshold (Side Cube project)
open QuantumFieldTheory.SpinField.Critical.Cut (box_subset)
open XY.Current (mem_internal)

def pre (L : Side) (A : Finset (Cube L)) : Finset (Cube (twice L)) :=
  univ.filter fun x => drop L x ∈ A

@[simp] theorem mem_pre (L : Side) (A : Finset (Cube L)) (x : Cube (twice L)) :
    x ∈ pre L A ↔ drop L x ∈ A := by
  simp [pre]

private theorem drop_place (L : Side) {c : Cube L} {d : Cube (twice L)}
    (hd : drop L d = c) (x : Site) :
    drop L (place (project (twice L)) d x) = place (project L) c x := by
  simp only [place,map_add,hd,drop_project]

private theorem mem_patch {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {p : Site →+ T} {c : T} {r : ℕ} {y : T} :
    y ∈ patch p c r ↔ ∃ x ∈ box r, place p c x = y :=
  mem_image

private theorem disjoint_patches (L : Side) {r : ℕ}
    (hi : Set.InjOn (project L) (↑(box (5*r)) : Set Site)) (c : Cube L) :
    ((univ.filter fun d => drop L d = c : Finset (Cube (twice L))) : Set (Cube (twice L))).PairwiseDisjoint
      (fun d => patch (project (twice L)) d r) := by
  intro d hd e he hde
  change Disjoint (patch (project (twice L)) d r) (patch (project (twice L)) e r)
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,hax⟩ := mem_patch.mp hx
  obtain ⟨b,hb,hbx⟩ := mem_patch.mp hy
  have hdc := (mem_filter.mp hd).2
  have hec := (mem_filter.mp he).2
  have h := congrArg (drop L) (hax.trans hbx.symm)
  rw [drop_place L hdc,drop_place L hec] at h
  have hab : a = b := hi (box_subset (by omega) ha) (box_subset (by omega) hb) (add_left_cancel h)
  subst b
  exact hde (add_right_cancel (hax.trans hbx.symm))

private theorem pre_union_patch (L : Side) (c : Cube L) (r : ℕ) (A : Finset (Cube L)) :
    pre L (A ∪ patch (project L) c r) = pre L A ∪
      (univ.filter fun d => drop L d = c).biUnion (fun d => patch (project (twice L)) d r) := by
  ext x
  rw [mem_pre,mem_union,mem_union,mem_pre,mem_biUnion]
  apply or_congr Iff.rfl
  constructor
  · intro hx
    obtain ⟨a,ha,hax⟩ := mem_patch.mp hx
    let d := x - project (twice L) a
    have hd : drop L d = c := by
      dsimp only [d]
      rw [map_sub,drop_project,← hax]
      exact add_sub_cancel_right _ _
    refine ⟨d, mem_filter.mpr ⟨mem_univ _,hd⟩,mem_patch.mpr ⟨a,ha,?_⟩⟩
    exact sub_add_cancel x _
  · rintro ⟨d,hd,hx⟩
    obtain ⟨a,ha,hax⟩ := mem_patch.mp hx
    have he := congrArg (drop L) hax
    rw [drop_place L (mem_filter.mp hd).2] at he
    exact mem_patch.mpr ⟨a,ha,he⟩

private theorem retained_pre (L : Side) {d : Cube (twice L)} {c : Cube L}
    (hd : drop L d = c) (Ω : Finset Site) (A : Finset (Cube L)) :
    retained (project (twice L)) d Ω (pre L A) = retained (project L) c Ω A := by
  ext e
  simp only [retained,mem_filter,mem_pre,drop_place L hd]

private theorem local_patch (L : Side) {r : ℕ}
    (hi : Set.InjOn (project L) (↑(box (5*r)) : Set Site))
    {d : Cube (twice L)} {c : Cube L} (hd : drop L d = c) {x : Site} (hx : x ∈ box (4*r)) :
    place (project (twice L)) d x ∈ patch (project (twice L)) d r ↔
      place (project L) c x ∈ patch (project L) c r := by
  constructor
  · intro h
    obtain ⟨a,ha,hax⟩ := mem_patch.mp h
    have he := congrArg (drop L) hax
    rw [drop_place L hd,drop_place L hd] at he
    exact mem_patch.mpr ⟨a,ha,he⟩
  · intro h
    obtain ⟨a,ha,hax⟩ := mem_patch.mp h
    have he : a = x :=
      hi (box_subset (by omega) ha) (box_subset (by omega) hx) (add_left_cancel hax)
    subst a
    exact mem_patch.mpr ⟨x,ha,rfl⟩

private theorem change_patch (L : Side) {r : ℕ}
    (hi : Set.InjOn (project L) (↑(box (5*r)) : Set Site))
    {d : Cube (twice L)} {c : Cube L} (hd : drop L d = c) (A : Finset (Cube L)) :
    Pressure.change (project (twice L)) d r (pre L A) = Pressure.change (project L) c r A := by
  have hret : retained (project (twice L)) d (box (4*r))
        (pre L A ∪ patch (project (twice L)) d r) =
      retained (project L) c (box (4*r)) (A ∪ patch (project L) c r) := by
    ext e
    simp only [retained,mem_filter,mem_union,mem_pre,drop_place L hd]
    refine and_congr_right fun he => ?_
    rw [local_patch L hi hd (mem_internal.mp he).1]
  unfold Pressure.change price
  rw [hret,retained_pre L hd]

/-- The complete lifted window decomposes over the fiber, with the
same local log-partition increment on each sheet. -/
theorem sheet (L : Side) {r : ℕ} (hr : 1 ≤ r) (h : 32*r ≤ L.val)
    (c : Cube L) (A : Finset (Cube L)) :
    let q := project (twice L)
    let s := univ.filter fun d => drop L d = c
    let P := fun d => patch q d r
    (s : Set (Cube (twice L))).PairwiseDisjoint P ∧
      pre L (A ∪ patch (project L) c r) = pre L A ∪ s.biUnion P ∧
      ∀ d ∈ s, Pressure.change q d r (pre L A) = Pressure.change (project L) c r A := by
  have hi := chart L hr h
  exact ⟨disjoint_patches L hi c,pre_union_patch L c r A,
    fun d hd => change_patch L hi (mem_filter.mp hd).2 A⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Grid
end
