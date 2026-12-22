module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Shift

/-! Number of available labels at each site. All finite-clone
identities keep the labels distinct before this projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L]
variable {π : L → I} {S T : Finset L} {a : L} {i : I} {m : ℕ}

def fiber (π : L → I) (S : Finset L) (i : I) := S.filter fun x => π x = i
def count (π : L → I) (S : Finset L) (i : I) := (fiber π S i).card

omit [DecidableEq L] in
theorem mem_fiber : a ∈ fiber π S i ↔ a ∈ S ∧ π a = i := Finset.mem_filter

omit [DecidableEq L] in
theorem count_pos (ha : a ∈ S) (he : π a = i) : 0 < count π S i :=
  Finset.card_pos.mpr ⟨a,mem_fiber.mpr ⟨ha,he⟩⟩

omit [DecidableEq L] in
theorem count_empty (π : L → I) : count π ∅ = 0 := by
  funext i
  simp [count,fiber]

omit [DecidableEq L] in
theorem count_zero : count π S = 0 ↔ S = ∅ := by
  refine ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_,
    fun h => by rw [h,count_empty]⟩
  exact (count_pos (π := π) ha rfl).ne' (congrFun h (π a))

def single (i : I) : I → ℕ := Pi.single i 1

theorem count_erase (ha : a ∈ S) (he : π a = i) :
    count π (S.erase a) + single i = count π S := by
  subst i
  funext j
  rw [Pi.add_apply,single]
  by_cases hj : j = π a
  · subst j
    rw [Pi.single_eq_same,count,count,show fiber π (S.erase a) (π a) =
      (fiber π S (π a)).erase a by
        ext; simp [mem_fiber,and_assoc]]
    exact Finset.card_erase_add_one (mem_fiber.mpr ⟨ha,rfl⟩)
  rw [Pi.single_eq_of_ne hj,add_zero,count,count]
  congr 1
  ext y
  simp only [mem_fiber,Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => hj (h.2.symm.trans (congrArg π he)),h.1⟩,h.2⟩⟩

omit [DecidableEq L] in
theorem count_le (π : L → I) (h : S ⊆ T) : count π S ≤ count π T :=
  fun _ => Finset.card_le_card (Finset.filter_subset_filter _ h)

variable [Fintype I]

def normal (m : ℕ) (n : I → ℕ) : ℝ :=
  ∏ i, ((n i).factorial:ℝ) / (m:ℝ)^(n i)

omit [DecidableEq I] in
theorem normal_pos (hm : 0 < m) (n : I → ℕ) : 0 < normal m n :=
  Finset.prod_pos fun _ _ => by positivity

omit [DecidableEq I] in
theorem normal_zero (m : ℕ) : normal m (0 : I → ℕ) = 1 := by simp [normal]

theorem normal_succ (hm : 0 < m) (n : I → ℕ) (i : I) :
    (m:ℝ) * normal m (n + single i) = ((n i:ℝ)+1) * normal m n := by
  let W := fun k : ℕ => (k.factorial:ℝ) / (m:ℝ)^k
  have he (v : I → ℕ) : normal m v = W (v i) * ∏ j ∈ Finset.univ.erase i, W (v j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => W (v j)) (Finset.mem_univ _)).symm
  have hh : ∏ j ∈ Finset.univ.erase i, W ((n + single i) j) =
      ∏ j ∈ Finset.univ.erase i, W (n j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Pi.add_apply,single,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]
  rw [he,he,hh,Pi.add_apply,single,Pi.single_eq_same,← mul_assoc,← mul_assoc]
  congr 1
  unfold W
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem normal_erase (hm : 0 < m) (ha : a ∈ S) (he : π a = i) :
    (count π S i:ℝ) * normal m (count π (S.erase a)) = (m:ℝ) * normal m (count π S) := by
  rw [← count_erase ha he,normal_succ hm,Pi.add_apply,single,Pi.single_eq_same,Nat.cast_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
