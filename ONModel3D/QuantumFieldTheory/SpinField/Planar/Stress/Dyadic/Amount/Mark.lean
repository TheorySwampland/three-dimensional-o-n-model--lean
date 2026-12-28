module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Incidence

/-!
# Reindexing all old roots of an insertion

A marked insertion at the origin changes exactly the windows in its
own local neighborhood. A fivefold enlargement contains every report
used by any of these windows. Outside that neighborhood the two local
terms cancel exactly.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (p : Part)
    {ω : Sample} {i k : Label} {r : ℕ}

def localRead (ω : Sample) (S : Finset Label) (i : Label) : Observable :=
  N.read W ν p ω i (S ∩ N.cut ω i)

def localSum (ω : Sample) (S : Finset Label) : Observable :=
  ∑ i ∈ S, N.localRead W ν p ω S i

theorem localRead_zero {S : Finset Label} (hi : i ∉ S) :
    N.localRead W ν p ω S i = 0 :=
  dite_eq_right (fun h => hi (Finset.mem_inter.mp h).1)

theorem mark_singleton (ha : N.anchor ω k = 0) :
    ((N.labels ω 0).filter fun j => j.1 = k.1) = {k} := by
  have hk : k ∈ (N.labels ω 0).filter fun j => j.1 = k.1 :=
    Finset.mem_filter.mpr ⟨(N.mem_labels ω 0 k).mpr ha, rfl⟩
  have h := Finset.card_le_one.mp (N.marks_card ω 0 k.1)
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun _ hi => h _ hi _ hk⟩

private theorem before (hi : i ∈ N.cut ω k) :
    let U := (N.overlay W ν p).update k.1
    (N.cut ω i).filter (fun j => j.1 = !k.1) ∪
      earlier (U.active ω i) (U.rank ω) k = N.patch ω k ∩ N.cut ω i := by
  ext j
  have he : j ∈ earlier (((N.overlay W ν p).update k.1).active ω i)
      (((N.overlay W ν p).update k.1).rank ω) k ↔
      (j ∈ N.cut ω i ∧ j.1 = k.1) ∧ priority ω j < priority ω k := by
    rw [earlier, Finset.mem_filter]
    exact and_congr Finset.mem_filter Iff.rfl
  rw [Finset.mem_union, Finset.mem_filter, he, Finset.mem_inter, mem_patch]
  by_cases hj : j ∈ N.cut ω i
  · have hu := N.cut_subset_larger hi hj
    cases j.1 <;> cases k.1 <;> simp [hj,hu]
  · simp [hj]

theorem change_eq (ω : Sample) (k i : Label) :
    ((N.overlay W ν p).update k.1).stage.change ω i k =
      N.localRead W ν p ω (insert k (N.patch ω k)) i -
        N.localRead W ν p ω (N.patch ω k) i := by
  let U := (N.overlay W ν p).update k.1
  have ha : k ∈ U.active ω i ↔ i ∈ N.cut ω k := by
    change k ∈ (N.cut ω i).filter (fun j => j.1 = k.1) ↔ _
    rw [Finset.mem_filter,and_iff_left rfl]
    exact ⟨N.cut_symm, N.cut_symm⟩
  change (if k ∈ U.active ω i then increment (U.read ω i) (U.active ω i)
    (U.rank ω) k else 0) = _
  by_cases hi : i ∈ N.cut ω k
  · rw [ite_eq_left (ha.mpr hi)]
    let A := (N.cut ω i).filter fun j => j.1 = !k.1
    let B := earlier (U.active ω i) (U.rank ω) k
    have he : A ∪ B = N.patch ω k ∩ N.cut ω i := N.before W ν p hi
    have ht : A ∪ insert k B = insert k (N.patch ω k) ∩ N.cut ω i := by
      have h₀ : A ∪ insert k B = insert k (A ∪ B) := by
        ext j
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      rw [h₀,he]
      ext j
      simp only [Finset.mem_insert,Finset.mem_inter]
      by_cases hj : j = k
      · subst j
        simp [N.cut_symm hi]
      · simp [hj]
    change N.read W ν p ω i (A ∪ insert k B) - N.read W ν p ω i (A ∪ B) = _
    rw [he,ht]
    rfl
  · rw [ite_eq_right (mt ha.mp hi)]
    have he : insert k (N.patch ω k) ∩ N.cut ω i = N.patch ω k ∩ N.cut ω i := by
      ext j
      by_cases hj : j = k
      · subst j
        simp [show k ∉ N.cut ω i from mt N.cut_symm hi]
      · simp [hj]
    rw [localRead,localRead,he,sub_self]

private theorem all_roots (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    N.larger.cut ω k ⊆ (box r).biUnion fun u => N.labels ω (-u) := by
  intro i hi
  have he := N.larger.near (N.larger.mem_cut.mp hi)
  change N.anchor ω i - N.anchor ω k ∈ box N.larger.reach at he
  rw [ha,sub_zero] at he
  have hle : N.larger.reach ≤ r := by have := N.larger_reach; omega
  have hu := Critical.Cut.box_subset hle he
  refine Finset.mem_biUnion.mpr ⟨-N.anchor ω i, ?_,(N.mem_labels _ _ _).mpr (neg_neg _).symm⟩
  rwa [Critical.mem_box_norm,norm_neg,← Critical.mem_box_norm]

private theorem localSum_eq {S T : Finset Label} (hst : S ⊆ T) :
    N.localSum W ν p ω S = ∑ i ∈ T, N.localRead W ν p ω S i :=
  Finset.sum_subset hst fun _ _ hi => N.localRead_zero W ν p hi

theorem total_eq (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) :
    total r (N.changes W ν p k.1 ω) =
      N.localSum W ν p ω (insert k (N.patch ω k)) -
        N.localSum W ν p ω (N.patch ω k) := by
  let U := (N.overlay W ν p).update k.1
  have ht := (N.patch_subset ω k).trans (N.all_roots hr ha)
  have hs := (Finset.subset_insert k _).trans ht
  have hd : Set.PairwiseDisjoint (box r : Set Site) (fun u => N.labels ω (-u)) := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact huv (neg_injective (((N.mem_labels _ _ _).mp hi).symm.trans
      ((N.mem_labels _ _ _).mp hj)))
  change (∑ u ∈ box r, ∑ j ∈ (N.labels ω 0).filter (fun l => l.1 = k.1),
    ∑ i ∈ N.labels ω (-u), U.stage.change ω i j) = _
  simp only [N.mark_singleton ha, Finset.sum_singleton]
  rw [N.localSum_eq W ν p ht, N.localSum_eq W ν p hs, ← Finset.sum_sub_distrib,
    Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
    N.change_eq W ν p ω k i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
