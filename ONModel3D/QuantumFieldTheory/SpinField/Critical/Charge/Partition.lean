module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Block

/-! Factorization of a sum over square-free monomials on disjoint blocks.
The target semiring may be complex, as in the spin integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι κ R : Type} [DecidableEq ι] {U : κ → Finset ι} {S T : Finset ι}

theorem sum_split [AddCommMonoid R] (hd : Disjoint S T) (F : Finset ι → R) :
    (∑ s ∈ (S ∪ T).powerset, F s) = ∑ s ∈ S.powerset, ∑ t ∈ T.powerset, F (s ∪ t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun s _ => (s ∩ S,s ∩ T)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht))
  · exact fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product,Finset.mem_powerset] at hp
    have hl := Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1)
    have hr := Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2)
    simp [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hp.1,
      Finset.inter_eq_left.mpr hp.2,hl,hr]
  · intro s hs
    rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hs)]

variable [CommSemiring R]

theorem sum_split_prod (hd : Disjoint S T) (F : Finset ι → R) (G H : Finset ι → R)
    (he : ∀ s ⊆ S, ∀ t ⊆ T, F (s ∪ t) = G s * H t) :
    (∑ s ∈ (S ∪ T).powerset, F s) = (∑ s ∈ S.powerset, G s) * ∑ t ∈ T.powerset, H t := by
  rw [sum_split hd,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht =>
    he s (Finset.mem_powerset.mp hs) t (Finset.mem_powerset.mp ht)

theorem sum_blocks (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (H : κ → Finset ι → R) (b : Finset κ) :
    (∑ s ∈ (b.biUnion U).powerset, ∏ i ∈ b, H i (s ∩ U i)) =
      ∏ i ∈ b, ∑ s ∈ (U i).powerset, H i s := by
  classical
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b hi ih =>
    have hdi : Disjoint (U i) (b.biUnion U) :=
      (Finset.disjoint_biUnion_right ..).mpr fun j hj => hd i j (fun h => hi (h.symm ▸ hj))
    rw [Finset.biUnion_insert,Finset.prod_insert hi,← ih]
    apply sum_split_prod hdi
    intro s hs t ht
    have he := Finset.disjoint_iff_inter_eq_empty.mp (hdi.symm.mono_left ht)
    rw [Finset.prod_insert hi,Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hs,
      he,Finset.union_empty]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hsj := (hdi.mono_left hs).mono_right (Finset.subset_biUnion_of_mem U hj)
    rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp hsj,Finset.empty_union]

theorem sum_blocks_mul (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (w : κ → Poly ι) (b : Finset κ) (φ : ℝ →* R) (H : κ → Finset ι → R) :
    (∑ s ∈ (b.biUnion U).powerset, φ (blocks U w b s) * ∏ i ∈ b, H i (s ∩ U i)) =
      ∏ i ∈ b, ∑ s ∈ (U i).powerset, φ (w i s) * H i s := by
  rw [← sum_blocks hd (fun i s => φ (w i s) * H i s)]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [blocks,Finset.mem_powerset.mp hs,ite_true,map_prod,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
