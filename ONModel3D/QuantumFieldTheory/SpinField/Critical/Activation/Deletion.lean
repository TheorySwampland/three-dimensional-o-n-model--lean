module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Wire

/-! Deleting a marked element from a finite subset. Common
reindexing for the random-subset estimate in os/vector/activate.md (3)
and the two finite polynomial derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

theorem notMem_of_subset_erase (h : S ⊆ A.erase x) : x ∉ S :=
  fun hx => Finset.notMem_erase x A (h hx)

theorem sum_marked (A : Finset α) (H : α → Finset α → ℝ) :
    ∑ S ∈ A.powerset, ∑ x ∈ S, H x S =
      ∑ x ∈ A, ∑ U ∈ (A.erase x).powerset, H x (insert x U) := by
  have he (S : Finset α) (hs : S ∈ A.powerset) :
      ∑ x ∈ S, H x S = ∑ x ∈ A, if x ∈ S then H x S else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hs)]
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hu := Charge.Multi.sum_insert_powerset (Finset.notMem_erase x A)
    (fun S => if x ∈ S then H x S else 0)
  rw [Finset.insert_erase hx] at hu
  rw [hu,Finset.sum_eq_zero (fun S hS => ite_eq_right
    (notMem_of_subset_erase (Finset.mem_powerset.mp hS))),zero_add]
  simp only [Finset.mem_insert_self,ite_true]

/-- The ratio for adding a previously absent index only. -/
def InsertionBound (A : Finset α) (Z : Finset α → ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ A, ∀ S ⊆ A, x ∉ S → Z (insert x S) ≤ B * Z S

theorem InsertionBound.delete {Z : Finset α → ℝ} {B s : ℝ}
    (hb : InsertionBound A Z B) (hz : ∀ U ⊆ A, 0 ≤ Z U) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (G : α → Finset α → ℝ) (hg : ∀ x ∈ A, ∀ U ⊆ A, 0 ≤ G x U) :
    ∑ S ∈ A.powerset, s^S.card * Z S * ∑ x ∈ S, G x (S.erase x) ≤
      s * B * ∑ U ∈ A.powerset, s^U.card * Z U * ∑ x ∈ A, G x U := by
  simp only [Finset.mul_sum]
  rw [sum_marked,Finset.sum_comm (s := A.powerset)]
  apply Finset.sum_le_sum
  intro x hx
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powerset_mono.mpr (Finset.erase_subset x A)) ?_)
  · apply Finset.sum_le_sum
    intro U hU
    have ht := Finset.mem_powerset.mp hU
    have ha := ht.trans (Finset.erase_subset _ _)
    have hn := notMem_of_subset_erase ht
    rw [Finset.erase_insert hn,Finset.card_insert_of_notMem hn,pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x hx U ha hn)
      (by positivity : 0 ≤ s^U.card * s)) (hg x hx U ha)).trans_eq (by ring)
  · intro U hU _
    have ha := Finset.mem_powerset.mp hU
    have := hz U ha
    have := hg x hx U ha
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
