module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Product
import Mathlib.Tactic.LinearCombination

/-! The two-group signature test. For fixed sums on the two groups, the
within-group squares are minimized by constant values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Matrix

variable {ι : Type} [Fintype ι]

theorem form_add (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    form (A+B) x x = form A x x + form B x x := by
  rw [form,add_mulVec,dotProduct_add,form,form]

theorem form_sub (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    form (A-B) x x = form A x x - form B x x := by
  rw [form,sub_mulVec,dotProduct_sub,form,form]

theorem form_smul (a : ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    form (a • A) x x = a * form A x x := by
  rw [form,smul_mulVec,dotProduct_smul,smul_eq_mul,form]

theorem binary_kernel {a b c x y : ℝ} (ha : 0 < a) (hd : a * c ≤ b^2)
    (h : a * x + b * y = 0) : a * x^2 + c * y^2 + 2 * b * x * y ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ ha
  have h0 : (a * x + b * y)^2 = 0 := by rw [h]; norm_num
  linear_combination y^2 * hd + h0

def reduced (a : ℝ) (m : ℕ) : ℝ := ((m : ℝ) - 1) / m * a

theorem reduced_pos {a : ℝ} {m : ℕ} (ha : 0 < a) (hm : 2 ≤ m) : 0 < reduced a m := by
  have h : (1 : ℝ) < m := by exact_mod_cast hm
  exact mul_pos (div_pos (sub_pos.mpr h) (by positivity)) ha

variable [DecidableEq ι]

def mask (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0

def withinGroup (S : Finset ι) : Matrix ι ι ℝ :=
  vecMulVec (mask S) (mask S) - diagonal (mask S)

def twoGroup (S T : Finset ι) (a b c : ℝ) : Matrix ι ι ℝ :=
  a • withinGroup S + c • withinGroup T +
    b • (vecMulVec (mask S) (mask T) + vecMulVec (mask T) (mask S))

theorem mask_dot (S : Finset ι) (x : ι → ℝ) : mask S ⬝ᵥ x = ∑ i ∈ S, x i := by
  simp [mask,dotProduct,ite_mul,Finset.sum_ite_mem]

theorem form_mask (S : Finset ι) (x : ι → ℝ) :
    form (diagonal (mask S)) x x = ∑ i ∈ S, (x i)^2 := by
  simp [form,dotProduct,mulVec_diagonal,mask,ite_mul,mul_ite,Finset.sum_ite_mem,sq]

theorem within_bound {S : Finset ι} {a : ℝ} (ha : 0 ≤ a) (hs : 2 ≤ S.card) (x : ι → ℝ) :
    a * form (withinGroup S) x x ≤ reduced a S.card * (mask S ⬝ᵥ x)^2 := by
  have h : (∑ i ∈ S, x i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (x i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) x
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [withinGroup,form_sub,form_outer,dotProduct_comm x,form_mask,mask_dot,reduced]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← mul_assoc _ _ ((∑ i ∈ S, x i)^2),← mul_assoc _ _ a,mul_div_cancel₀ _ hp.ne']
  linear_combination a * h

theorem onePositive_twoGroup {S T : Finset ι} {a b c : ℝ} {A : Matrix ι ι ℝ}
    (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) (ha : 0 < a) (hc : 0 ≤ c)
    (hd : reduced a S.card * reduced c T.card ≤ b^2) (hA : A.IsSymm)
    (he : A = twoGroup S T a b c) : OnePositive A := by
  apply onePositive_of_kernel hA
    (reduced a S.card • dotLinear (mask S) + b • dotLinear (mask T))
  intro x hx
  change reduced a S.card * (mask S ⬝ᵥ x) + b * (mask T ⬝ᵥ x) = 0 at hx
  have h := binary_kernel (reduced_pos ha hs) hd hx
  rw [he,twoGroup,form_add,form_add,form_smul,form_smul,form_smul,form_add,form_outer,
    form_outer,dotProduct_comm x (mask S),dotProduct_comm x (mask T)]
  linear_combination h + within_bound ha.le hs x + within_bound hc ht x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
