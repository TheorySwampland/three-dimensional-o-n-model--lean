module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Signature

/-! The weighted graph form of a nonnegative Hessian. Connectivity is
formulated using functions constant on the edges of the active graph,
so zero rows need not be removed from the finite index type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix

variable {ι : Type} {A : Matrix ι ι ℝ}

/-- All active rows belong to one component. -/
def Linked (A : Matrix ι ι ℝ) : Prop :=
  ∀ f : ι → ℝ, (∀ i j, 0 < A i j → f i = f j) →
    ∃ c : ℝ, ∀ i j, 0 < A i j → f i = c

theorem Linked.of_same_support {B : Matrix ι ι ℝ} (h : Linked A)
    (hs : ∀ i j, 0 < A i j ↔ 0 < B i j) : Linked B := by
  intro f hf
  obtain ⟨c,hc⟩ := h f (fun i j hij => hf i j ((hs i j).mp hij))
  exact ⟨c,fun i j hij => hc i j ((hs i j).mpr hij)⟩

variable [Fintype ι] {b : ι → ℝ}

theorem graph_energy (ha : A.IsSymm) (hb : ∀ i, 0 < b i) (x : ι → ℝ) :
    (∑ i, ∑ j, A i j * b i * b j * (x i / b i - x j / b j)^2) =
      2 * (∑ i, (A *ᵥ b) i / b i * (x i)^2) - 2 * form A x x := by
  let t (i j : ι) := (A i j * b j) / b i * x i^2
  have he (i j) : A i j * b i * b j * (x i / b i - x j / b j)^2 =
      t i j + t j i - 2 * (x i * (A i j * x j)) := by
    unfold t
    rw [ha.apply i j]
    have hi := (hb i).ne'
    have hj := (hb j).ne'
    field_simp
    ring
  have hr (i) : ∑ j, t i j = (A *ᵥ b) i / b i * x i ^ 2 := by
    simp only [t,div_eq_mul_inv,← Finset.sum_mul,mulVec,dotProduct]
  have hsum : ∑ i, ∑ j, t j i = ∑ i, ∑ j, t i j := Finset.sum_comm
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hsum]
  simp only [hr,form,mulVec,dotProduct,two_mul]

theorem graph_equality (ha : A.IsSymm) (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, (A *ᵥ b) i ≤ b i) {x : ι → ℝ} (hx : x ⬝ᵥ x ≤ form A x x) :
    ∀ i j, 0 < A i j → x i / b i = x j / b j := by
  let t (i j : ι) := A i j * b i * b j * (x i / b i - x j / b j)^2
  have ht (i j) : 0 ≤ t i j := mul_nonneg
    (mul_nonneg (mul_nonneg (hn i j) (hb i).le) (hb j).le) (sq_nonneg _)
  have hrow (i) : 0 ≤ ∑ j, t i j := Finset.sum_nonneg fun _ _ => ht i _
  have hq : ∑ i, (A *ᵥ b) i / b i * x i ^ 2 ≤ x ⬝ᵥ x := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (hb i)).mpr (hu i))
  have hz : ∑ i, ∑ j, t i j = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => hrow i)
    rw [show (∑ i, ∑ j, t i j) = _ from graph_energy ha hb x]
    linarith only [hq,hx]
  intro i j hij
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hrow i).mp hz i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ht i j).mp hi j (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
    (mul_pos (mul_pos hij (hb i)) (hb j)).ne' hj))

theorem Linked.mulVec_eq_smul (hl : Linked A) (ha : A.IsSymm) (hn : ∀ i j, 0 ≤ A i j)
    (hb : ∀ i, 0 < b i) (hu : ∀ i, (A *ᵥ b) i ≤ b i) {x : ι → ℝ}
    (hx : x ⬝ᵥ x ≤ form A x x) : ∃ c : ℝ, A *ᵥ x = c • (A *ᵥ b) := by
  obtain ⟨c,hc⟩ := hl (fun i => x i / b i) (graph_equality ha hn hb hu hx)
  refine ⟨c,?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  simp only [mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (hn i j).eq_or_lt with hz | hp
  · rw [← hz,zero_mul,zero_mul,mul_zero]
  · rw [(div_eq_iff (hb j).ne').mp (hc j i (by rwa [ha.apply i j]))]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
