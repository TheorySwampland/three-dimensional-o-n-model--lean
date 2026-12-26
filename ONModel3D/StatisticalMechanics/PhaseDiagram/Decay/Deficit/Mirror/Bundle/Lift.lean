module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Cut

/-! The selected parts as a family of blocks on their own endpoint type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

def lift (U P : Finset ι) : Finset (Option ↥U) := (cutTo P U).map .some

def family (π : Finpartition D) (H : Finset ι) :=
  (touched π H).image (lift (core π H))

theorem mem_lift {x : ↥U} : some x ∈ lift U P ↔ x.val ∈ P :=
  (mem_map' .some).trans Price.mem_coarse

theorem none_lift (U P : Finset ι) : none ∉ lift U P := by simp [lift]

theorem card_lift (hp : P ⊆ U) : #(lift U P) = #P := by
  rw [lift,card_map,Block.card_coarse,inter_eq_right.2 hp]

theorem lift_inj {Q : Finset ι} (hp : P ⊆ U) (hq : Q ⊆ U)
    (he : lift U P = lift U Q) : P = Q := by
  ext i
  by_cases hi : i ∈ U
  · exact (mem_lift (x := ⟨i,hi⟩)).symm.trans (by rw [he,mem_lift])
  · exact iff_of_false (mt (fun h => hp h) hi) (mt (fun h => hq h) hi)

theorem core_inj (π : Finpartition D) (H : Finset ι) :
    Set.InjOn (lift (core π H)) (touched π H) :=
  fun _ hp _ hq => lift_inj (subset_active hp) (subset_active hq)

theorem family_none (B) (hB : B ∈ family π H) : none ∉ B := by
  obtain ⟨P,_,rfl⟩ := mem_image.1 hB
  exact none_lift _ _

theorem family_cover (π : Finpartition D) (H : Finset ι) (k : ↥(core π H)) :
    ∃ B ∈ family π H, some k ∈ B := by
  obtain ⟨P,hP,hk⟩ := mem_core.1 k.2
  exact ⟨_,mem_image_of_mem _ hP, mem_lift.2 hk⟩

theorem family_hit (π : Finpartition D) (H : Finset ι) (B) (hB : B ∈ family π H) :
    ∃ k ∈ cutTo H (core π H), some k ∈ B := by
  obtain ⟨P,hP,rfl⟩ := mem_image.1 hB
  obtain ⟨k,hk,hk'⟩ := not_disjoint_iff.1 (mem_filter.1 hP).2
  exact ⟨⟨k,subset_active hP hk⟩,Price.mem_coarse.2 hk', mem_lift.2 hk⟩

theorem family_sum (π : Finpartition D) (H : Finset ι) :
    ∑ B ∈ family π H, #B = Fintype.card ↥(core π H) := by
  rw [family,sum_image (core_inj π H),Fintype.card_coe,core,(touched_pieces π H).card]
  exact sum_congr rfl fun _ hP => card_lift (subset_active hP)

theorem family_ok (h : Block.Allowed π A C) (H : Finset ι) : Cumulant.Family (family π H) := by
  constructor
  · intro B hB E hE hne
    obtain ⟨P,hP,rfl⟩ := mem_image.1 hB
    obtain ⟨Q,hQ,rfl⟩ := mem_image.1 hE
    refine disjoint_left.2 ?_
    rintro (_ | x) hx hy
    · exact none_lift _ _ hx
    · exact hne (congrArg _ (π.eq_of_mem_parts (mem_filter.1 hP).1 (mem_filter.1 hQ).1
        (mem_lift.1 hx) (mem_lift.1 hy)))
  · intro B hB
    obtain ⟨P,hP,rfl⟩ := mem_image.1 hB
    rw [card_lift (U := core π H) (subset_active hP)]
    exact (h P (mem_filter.1 hP).1).1

def inclusion (h : P ⊆ U) : ↥P ↪ Option ↥U :=
  ⟨fun k => some ⟨k.val,h k.property⟩,fun _ _ he =>
    Subtype.ext (congrArg (fun x : ↥U => x.val) (Option.some.inj he))⟩

theorem map_inclusion (h : P ⊆ U) : univ.map (inclusion h) = lift U P := by
  ext k
  constructor
  · intro hk
    obtain ⟨x,_,rfl⟩ := mem_map.1 hk
    exact mem_lift.2 x.2
  · intro hk
    cases k with
    | none => exact (none_lift _ _ hk).elim
    | some k =>
      exact mem_map.2 ⟨⟨k.1,mem_lift.1 hk⟩,mem_univ _,rfl⟩

open MeasureTheory
open Cumulant.Count (kernel)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem cum_lift (h : P ⊆ U) (hp : P.Nonempty) (x : ι → Site) :
    Cumulant.cum ν.toMeasure
      (fun z : Option ↥U => z.elim (fun _ => 0) fun k => amp i j (x k)) (lift U P) =
      kernel i j ν (fun k : ↥P => x k) := by
  rw [← map_inclusion h, Cumulant.cum]
  have : Nonempty ↥P := hp.to_subtype
  exact Table.Partition.cumulant_map _ _ _ univ_nonempty

theorem prod_family (π : Finpartition D) (H : Finset ι) (x : ι → Site) :
    ∏ B ∈ family π H, Cumulant.cum ν.toMeasure
      (fun z : Option ↥(core π H) => z.elim (fun _ => 0) fun k => amp i j (x k)) B =
    ∏ P ∈ touched π H, kernel i j ν (fun k : ↥P => x k) := by
  rw [family,prod_image (core_inj π H)]
  exact prod_congr rfl fun P hP =>
    cum_lift (subset_active hP) (π.nonempty_of_mem_parts (mem_filter.1 hP).1) x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end
