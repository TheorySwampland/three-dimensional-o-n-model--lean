module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Frontier

/-! Successively select a point of maximum remaining weight and
discard the points at distance at most sixty-four from it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

theorem finite_cover (r : ℕ) : ∃ d : ℕ, ∀ x : Site,
    ∃ V : Finset Site, x ∈ V ∧ V.card ≤ d ∧ ∀ y ∉ V, (r:ℝ) < ‖y-x‖ := by
  refine ⟨(box r).card, fun x => ⟨vicinity r x, self_mem r x, card_vicinity r x, ?_⟩⟩
  intro y hy
  exact lt_of_not_ge (fun he => hy (mem_vicinity.mpr he))

theorem cover : ∃ d : ℕ, ∀ x : Site,
    ∃ V : Finset Site, x ∈ V ∧ V.card ≤ d ∧ ∀ y ∉ V, 64 < ‖y-x‖ := by
  simpa only [Nat.cast_ofNat] using finite_cover 64

def multiplicity : ℝ := cover.choose

theorem multiplicity_nonneg : 0 ≤ multiplicity := Nat.cast_nonneg _

theorem sparse (f : Site → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Finset Site) :
    ∃ T ⊆ S, Separate T ∧ ∑ i ∈ S, f i ≤ multiplicity * ∑ i ∈ T, f i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hn
    · exact ⟨∅,by simp,by simp [Separate],by simp [he]⟩
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image S f hn
    obtain ⟨V,hv,hsize,hd⟩ := cover.choose_spec x
    have hlt : S \ V ⊂ S :=
      ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h hx)).2 hv⟩
    obtain ⟨T,ht,hs,hb⟩ := ih _ hlt
    have hu : x ∉ T := fun h => (Finset.mem_sdiff.mp (ht h)).2 hv
    refine ⟨insert x T,Finset.insert_subset_iff.mpr ⟨hx,ht.trans hlt.1⟩,?_,?_⟩
    · rw [Separate,Finset.coe_insert,Set.pairwise_insert_of_notMem (show x ∉ (T : Set Site) from hu)]
      refine ⟨hs,fun y hy => ?_⟩
      have he := hd y (Finset.mem_sdiff.mp (ht hy)).2
      exact ⟨by rw [norm_sub_rev]; exact he,he⟩
    · rw [Finset.sum_insert hu,mul_add,← Finset.sum_inter_add_sum_sdiff S V]
      refine add_le_add ?_ hb
      have hcard : (S ∩ V).card ≤ cover.choose :=
        (Finset.card_le_card (show S ∩ V ⊆ V from Finset.inter_subset_right)).trans hsize
      refine (Finset.sum_le_sum (s := S ∩ V) (fun y hy =>
        hm y (Finset.mem_inter.mp hy).1)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hf _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
