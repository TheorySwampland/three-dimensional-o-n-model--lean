module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Cluster
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Bound

/-! Count disjoint clusters after removing the clusters carrying an exceptional fine label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

variable [Fintype ι] {U T : Finset ι}

open scoped Classical in
def groups (x : ι → Site) (Y V : ℝ) :=
  (univ : Finset ι).powerset.filter (Cluster x Y V)

omit [DecidableEq ι] in
theorem mem_groups : U ∈ groups x Y V ↔ Cluster x Y V U := by simp [groups]

omit [DecidableEq ι] in
theorem distinct (hy : 4*Y < V) {U T : Finset ι} (h : U ∈ groups x Y V)
    (h' : T ∈ groups x Y V) (hne : U ≠ T) : Disjoint U T := by
  rw [disjoint_left]
  intro i hi hi'
  have a := mem_groups.mp h
  have b := mem_groups.mp h'
  exact hne (Subset.antisymm (b.unique a hy hi' hi) (a.unique b hy hi hi'))

def kept (x : ι → Site) (Y V : ℝ) (E : Finset ι) :=
  (groups x Y V).filter fun U => Disjoint U E

theorem mem_kept : U ∈ kept x Y V E ↔ Cluster x Y V U ∧ Disjoint U E := by
  simp only [kept,mem_filter,mem_groups]

theorem kept_disjoint (hy : 4*Y < V) (x : ι → Site) (E : Finset ι) :
    (kept x Y V E : Set (Finset ι)).PairwiseDisjoint id :=
  fun _ h _ h' => distinct hy (mem_filter.mp h).1 (mem_filter.mp h').1

theorem groups_card (hy : 0 ≤ Y) (x : ι → Site) (V : ℝ) :
    #(exposed x Y V) ≤ 2 * #(groups x Y V) := by
  have ht : exposed x Y V ⊆ (groups x Y V).biUnion id := by
    intro i hi
    obtain ⟨U,hU,hi'⟩ := (mem_exposed.mp hi).cluster hy
    exact mem_biUnion.mpr ⟨U,mem_groups.mpr hU,hi'⟩
  exact (card_le_card ht).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ 2 fun U hu => (mem_groups.mp hu).small).trans_eq (by simp [mul_comm])))

theorem kept_card (hy : 4*Y < V) (x : ι → Site) (E : Finset ι) :
    #(groups x Y V) ≤ #(kept x Y V E) + #E := by
  let G := groups x Y V
  let K := kept x Y V E
  have hh (U) (hu : U ∈ G \ K) : ∃ i ∈ U, i ∈ E := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
    exact not_disjoint_iff.mp fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)
  choose a ha hb using hh
  have he : #(G \ K) ≤ #E := by
    let f : ↥(G \ K) → ↥E := fun U => ⟨a U U.2,hb U U.2⟩
    have hi : Function.Injective f := by
      intro U T e
      apply Subtype.ext
      by_contra hn
      have ht := distinct hy (mem_sdiff.mp U.2).1 (mem_sdiff.mp T.2).1 hn
      have hf : a U U.2 = a T T.2 := congrArg Subtype.val e
      exact disjoint_left.mp ht (ha U U.2) (hf.symm ▸ ha T T.2)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi
  have hc := card_sdiff_add_card_eq_card (show K ⊆ G from filter_subset _ _)
  change #G ≤ #K + #E
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
