module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Product

/-! A finite family of factors in a common ambient type. Off-block
coefficients are set to zero, including for an empty family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι κ : Type} [DecidableEq ι]
variable {U : κ → Finset ι} {w : κ → Poly ι} {d : κ → ℕ}

def blocks (U : κ → Finset ι) (w : κ → Poly ι) (b : Finset κ) : Poly ι :=
  fun s => if s ⊆ b.biUnion U then ∏ i ∈ b, w i (s ∩ U i) else 0

theorem supported_blocks (U : κ → Finset ι) (w : κ → Poly ι) (b : Finset κ) :
    Supported (b.biUnion U) (blocks U w b) := by
  intro s hs
  by_contra h
  simp [blocks,h] at hs

theorem blocks_insert [DecidableEq κ] {i : κ} {b : Finset κ} (hi : i ∉ b)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (w : κ → Poly ι) :
    blocks U w (insert i b) = tensor (U i) (w i) (blocks U w b) := by
  ext s
  have hsub : s ⊆ U i ∪ b.biUnion U ↔ s \ U i ⊆ b.biUnion U := by
    constructor
    · intro h j hj
      obtain ⟨hj',hj''⟩ := Finset.mem_sdiff.mp hj
      exact (Finset.mem_union.mp (h hj')).resolve_left hj''
    · intro h j hj
      by_cases hji : j ∈ U i
      · exact Finset.mem_union_left _ hji
      exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨hj,hji⟩))
  have he : (∏ j ∈ b, w j ((s \ U i) ∩ U j)) = ∏ j ∈ b, w j (s ∩ U j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : j ≠ i := fun h => hi (h ▸ hj)
    have hset : (s \ U i) ∩ U j = s ∩ U j := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Finset.disjoint_left.mp (hd j i hij) h.2⟩,h.2⟩⟩
    rw [hset]
  simp only [blocks,tensor,Finset.biUnion_insert,hsub,Finset.prod_insert hi,he,mul_ite,mul_zero]

theorem blocks_empty_degree (U : κ → Finset ι) (w : κ → Poly ι) : Degree 0 (blocks U w ∅) := by
  intro s hs
  by_cases h : s = ∅
  · simp [h]
  simp [blocks,h] at hs

variable [Fintype ι]

theorem regular_blocks (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hs : ∀ i, Supported (U i) (w i)) (hr : ∀ i, Regular (d i) (w i)) (b : Finset κ) :
    Regular (∑ i ∈ b, d i) (blocks U w b) := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply regular_low _ (blocks_empty_degree _ _) zero_le_one
    intro s
    by_cases h : s = ∅ <;> simp [blocks,h]
  | @insert i b hi ih =>
    rw [blocks_insert hi hd,Finset.sum_insert hi]
    apply (hr i).tensor ih (hs i)
    apply (supported_blocks _ _ _).mono
    rw [Finset.subset_compl_iff_disjoint_right,Finset.disjoint_biUnion_left]
    exact fun j hj => hd _ _ (fun h => hi (h ▸ hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
