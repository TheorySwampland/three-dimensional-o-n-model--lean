module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Section

/-! Product of factors on disjoint variable sets. The mask selects the
first factor, leaving the complementary coordinates to the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} {f g : Poly ι} {d e : ℕ} {S T : Finset ι}

def Supported (S : Finset ι) (f : Poly ι) : Prop := ∀ s, f s ≠ 0 → s ⊆ S

theorem Supported.mono (hf : Supported S f) (h : S ⊆ T) : Supported T f :=
  fun s hs => (hf s hs).trans h

theorem Supported.zero_of_notMem (hf : Supported S f) {i : ι} (hi : i ∉ S) : f {i} = 0 := by
  by_contra h
  exact hi (hf _ h (Finset.mem_singleton_self i))

variable [DecidableEq ι] {i : ι}

theorem Supported.part (hf : Supported S f) (i : ι) : Supported S (part i f) := by
  intro s hs
  by_cases h : i ∈ s
  · simp [Multi.part,h] at hs
  exact (Finset.subset_insert i s).trans (hf _ (by simpa [Multi.part,h] using hs))

def tensor (S : Finset ι) (f g : Poly ι) : Poly ι := fun s => f (s ∩ S) * g (s \ S)

theorem tensor_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) (S : Finset ι) : 0 ≤ tensor S f g :=
  fun _ => mul_nonneg (hf _) (hg _)

theorem Degree.tensor (hf : Degree d f) (hg : Degree e g) (S : Finset ι) :
    Degree (d+e) (tensor S f g) := by
  intro s hs
  change f (s ∩ S) * g (s \ S) ≠ 0 at hs
  rw [← Finset.card_inter_add_card_sdiff s S,hf _ (left_ne_zero_of_mul hs),
    hg _ (right_ne_zero_of_mul hs)]

theorem part_tensor_left (hi : i ∈ S) (f g : Poly ι) :
    part i (tensor S f g) = tensor S (part i f) g := by
  ext s
  by_cases hs : i ∈ s <;> simp [tensor,part,hi,hs,Finset.insert_inter_of_mem hi,
    Finset.insert_sdiff_of_mem _ hi]

theorem part_tensor_right (hi : i ∉ S) (f g : Poly ι) :
    part i (tensor S f g) = tensor S f (part i g) := by
  ext s
  by_cases hs : i ∈ s <;> simp [tensor,part,hi,hs,Finset.insert_inter_of_notMem hi,
    Finset.insert_sdiff_of_notMem _ hi]

theorem tensor_of_right_zero (hf : Supported S f) (hg : Degree 0 g) :
    tensor S f g = g ∅ • f := by
  ext s
  by_cases h : s ⊆ S
  · simp [tensor,Finset.inter_eq_left.mpr h,Finset.sdiff_eq_empty_iff_subset.mpr h,mul_comm]
  have hf' : f s = 0 := by
    by_contra hs
    exact h (hf s hs)
  have hg' : g (s \ S) = 0 := by
    by_contra hs
    exact h (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (hg _ hs)))
  simp [tensor,hf',hg']

theorem tensor_splice (S s t : Finset ι) (f g : Poly ι) :
    tensor S f g (s ∩ S ∪ t \ S) = f (s ∩ S) * g (t \ S) := by
  have hl : (s ∩ S) \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.inter_subset_right
  have hr : (t \ S) \ S = t \ S := Finset.sdiff_eq_self_of_disjoint Finset.disjoint_sdiff.symm
  simp [tensor,Finset.union_inter_distrib_right,Finset.union_sdiff_distrib,hl,hr]

theorem tensor_joined (hf : Degree (d+1) f) (hg : Degree (e+1) g) (S : Finset ι) :
    Joined (tensor S f g) := by
  intro p hp
  by_cases h : ∃ s, tensor S f g s ≠ 0
  · obtain ⟨s,hs⟩ := h
    change f (s ∩ S) * g (s \ S) ≠ 0 at hs
    have hs' := left_ne_zero_of_mul hs
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (s ∩ S).card by rw [hf _ hs']; omega)
    refine ⟨p i,?_⟩
    intro t ht j hj
    have ht' : g (t \ S) ≠ 0 := right_ne_zero_of_mul ht
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (t \ S).card by rw [hg _ ht']; omega)
    have hst : tensor S f g (s ∩ S ∪ t \ S) ≠ 0 := by
      rw [tensor_splice]
      exact mul_ne_zero hs' ht'
    exact (hp _ ht _ hj _ (Finset.mem_sdiff.mp hk).1).trans
      (hp _ hst _ (Finset.mem_union_right _ hk) _ (Finset.mem_union_left _ hi))
  · exact ⟨0,fun s hs => (h ⟨s,hs⟩).elim⟩

variable [Fintype ι]

theorem tensor_comm (S : Finset ι) (f g : Poly ι) : tensor S f g = tensor Sᶜ g f := by
  ext s
  simp [tensor,Finset.sdiff_eq_inter_compl,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
