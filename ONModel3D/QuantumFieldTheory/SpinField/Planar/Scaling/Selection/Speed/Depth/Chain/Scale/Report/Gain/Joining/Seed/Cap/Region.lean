module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Marked

/-! Keep the second registration unchanged away from the occupied
parent cells. Every connected component disjoint from the roots
and the newly retained placement has its original fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
variable {I J X A : Type} [CommSemiring A]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)} {P : Finset X}
    (r : Registration G S H T J)

def away (H : Gas X) (T : Finset (Finset X)) (P : Finset X) :=
  T.filter fun s => H.Apart P s

def close (H : Gas X) (D : Finset J) (U : J → Finset X) (P : Finset X) :=
  D.filter fun i => ¬H.Apart P (U i)

def adjacent (H : Gas X) (D : Finset J) (U : J → Finset X) (i : J) :=
  close H D U (U i)

def remote (H : Gas X) (D : Finset J) (U : J → Finset X) (P : Finset X) :=
  D.filter fun i => H.Apart P (U i)

theorem free_eq {D : Finset J} (hd : D ⊆ r.domain)
    (hs : ∀ i ∈ r.domain, H.Apart P (r.site i) → i ∈ D) (V : Finset J) :
    free (adjacent H D r.site) (close H D r.site P) D V =
      remote H r.domain r.site (P ∪ V.biUnion r.site) := by
  ext i
  rw [free,remote,mem_filter,mem_filter]
  constructor
  · rintro ⟨hi,hr,_,he⟩
    refine ⟨hd hi,fun x hx y hy h => ?_⟩
    rcases mem_union.mp hx with hx|hx
    · exact hr (mem_filter.mpr ⟨hi,fun hp => hp x hx y hy h⟩)
    obtain ⟨j,hj,hu⟩ := mem_biUnion.mp hx
    exact he j hj (mem_filter.mpr ⟨hi,fun hp => hp x hu y hy h⟩)
  rintro ⟨hi,ha⟩
  have hp : H.Apart P (r.site i) := fun x hx => ha x (mem_union_left _ hx)
  refine ⟨hs i hi hp,fun h => (mem_filter.mp h).2 hp,fun h => ?_,fun j hj h => ?_⟩
  · obtain ⟨x,hx⟩ := r.place.occupied i hi
    exact ha x (mem_union_right _ (mem_biUnion.mpr ⟨i,h,hx⟩)) x hx (H.self x)
  exact (mem_filter.mp h).2 fun x hx => ha x (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hx⟩))

theorem sets_eq (P : Finset X) :
    sets H (remote H r.domain r.site P) r.site =
      Translation.Vacuum.over (sets H r.domain r.site) (fun t => t.biUnion r.site) (away H T P) := by
  ext s
  simp only [sets,pieces,Translation.Vacuum.over,away,mem_filter,mem_powerset]
  constructor
  · rintro ⟨hs,hc⟩
    have hd : s ⊆ r.domain := hs.trans (filter_subset _ _)
    refine ⟨⟨hd,hc⟩,r.support s (mem_filter.mpr ⟨mem_powerset.mpr hd,hc⟩),?_⟩
    intro x hx y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp (hs hi)).2 x hx y hy
  rintro ⟨⟨hs,hc⟩,_,he⟩
  exact ⟨fun i hi => mem_filter.mpr ⟨hs hi,fun x hx y hy =>
    he x hx y (mem_biUnion.mpr ⟨i,hi,hy⟩)⟩,hc⟩

theorem remote_partition (P : Finset X) (W : J → A) :
    (lift G r.label).partition W (remote H r.domain r.site P) =
      (blocks H).partition (r.result W) (away H T P) := by
  have hd : remote H r.domain r.site P ⊆ r.domain := filter_subset _ _
  have hp : Placement (lift G r.label) H (remote H r.domain r.site P) r.site :=
    ⟨fun i hi => r.place.occupied i (hd hi),
      fun i hi j hj => r.place.contact i (hd hi) j (hd hj)⟩
  rw [hp.group,sets_eq]
  exact (project_support H r.site r.domain r.place.occupied).fold_over (compatibleProduct (lift G r.label) W) (away H T P)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
