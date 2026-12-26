module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Slot
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Tensor
import Mathlib.Tactic

/-! Two equal row indices may be summed out by column orthogonality.
This gives the equivariance of tensor contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}
variable [Fintype J] [DecidableEq J]

variable {a b : J}

theorem product_split (hab : a ≠ b) (f : J → ℂ) :
    ∏ k, f k = f a * f b * ∏ k : Rest a b, f k.val := by
  have he (k : J) : k ∈ (univ.erase a).erase b ↔ k ≠ a ∧ k ≠ b := by
    simp [and_comm]
  rw [← mul_prod_erase univ f (mem_univ a),← mul_prod_erase _ f
    (show b ∈ univ.erase a from mem_erase.mpr ⟨hab.symm,mem_univ _⟩),
    ← mul_assoc,prod_subtype _ he]

theorem entry_fill (g : GroupO N) (hab : a ≠ b) (i j : Rest a b → Fin N)
    (r s p q : Fin N) :
    entry g (fill i r s) (fill j p q) =
      (g.val r p : ℂ) * (g.val s q : ℂ) * entry g i j := by
  rw [entry,product_split hab]
  simp only [fill_left,fill_right hab,fill_rest,entry]

theorem entry_trace (g : GroupO N) (hab : a ≠ b) (i j : Rest a b → Fin N)
    (p q : Fin N) :
    ∑ k, entry g (fill i k k) (fill j p q) = if p = q then entry g i j else 0 := by
  simp only [entry_fill g hab,← sum_mul,columns,ite_mul,one_mul,zero_mul]

omit [Fintype J] in
def contract (N : ℕ+) (a b : J) : Tensor N J →ₗ[ℂ] Tensor N (Rest a b) where
  toFun v i := ∑ k, v (fill i k k)
  map_add' v w := by funext i; simp only [Pi.add_apply,sum_add_distrib]
  map_smul' c v := by funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]

omit [Fintype J] in
theorem contract_apply (v : Tensor N J) (a b : J) (i : Rest a b → Fin N) :
    contract N a b v i = ∑ k, v (fill i k k) := rfl

theorem contract_rotate (g : GroupO N) (hab : a ≠ b) (v : Tensor N J) :
    contract N a b (rotate g v) = rotate g (contract N a b v) := by
  funext i
  simp only [contract_apply,rotate_apply]
  rw [sum_comm,← Equiv.sum_comp (splitIndex (N := N) hab).symm]
  simp only [Fintype.sum_prod_type,splitIndex,Equiv.coe_fn_symm_mk,← sum_mul,entry_trace g hab,
    ite_mul,zero_mul]
  simp [mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
