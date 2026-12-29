module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! The squared norms before and after inserting a middle slab are a Gram
vector's squared length and its quadratic form against the reshuffled slab. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Matrix
open scoped Kronecker

variable {A X R U G : Type} [Fintype R]

def close (F : A → X → R → ℝ) : Matrix (X × X) (A × A) ℝ :=
  fun x a => ∑ r, F a.1 x.1 r * F a.2 x.2 r

def extend (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ) :
    Matrix ((X × X) × U) (A × A × G) ℝ :=
  fun x a => ∑ r, ∑ s, F a.1 x.1.1 r * F a.2.1 x.1.2 s * M (x.2,a.2.2) (r,s)

variable [Fintype A] [Fintype X]

private def halfTable (F : A → X → R → ℝ) : Matrix (A × X) R ℝ :=
  fun x r => F x.1 x.2 r

def insertKernel (F : A → X → R → ℝ) (z : R × R) : ℝ :=
  ∑ a, ∑ x, F a x z.1 * F a x z.2

omit [Fintype R] in
private theorem kernel_gram (F : A → X → R → ℝ) (r s : R) :
    ((halfTable F)ᵀ * halfTable F) r s = insertKernel F (r,s) := by
  simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,halfTable,insertKernel]

private theorem trace_gram {K L : Type} [Fintype K] [Fintype L] (M : Matrix K L ℝ) :
    (M*Mᵀ).trace = ∑ z : K × L, (M z.1 z.2)^2 := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,pow_two,Fintype.sum_prod_type]

theorem trace_close_eq (F : A → X → R → ℝ) :
    (close F * (close F)ᵀ).trace = insertKernel F ⬝ᵥ insertKernel F := by
  let D := halfTable F
  let S := D * Dᵀ
  have he : (close F * (close F)ᵀ).trace = (S*Sᵀ).trace := by
    rw [trace_gram,trace_gram]
    let e := (Equiv.prodProdProdComm X X A A).trans
      ((Equiv.prodComm X A).prodCongr (Equiv.prodComm X A))
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨⟨x,y⟩,⟨a,b⟩⟩
    rfl
  rw [he]
  calc
    _ = ((Dᵀ*D)*(Dᵀ*D)).trace := by
      dsimp only [S]
      rw [transpose_mul,transpose_transpose,Matrix.mul_assoc D,trace_mul_comm D]
      simp only [Matrix.mul_assoc]
    _ = ((Dᵀ*D)*(Dᵀ*D)ᵀ).trace := by rw [transpose_mul,transpose_transpose]
    _ = _ := by simp only [trace_gram,dotProduct,pow_two,D,kernel_gram]

variable [Fintype U] [Fintype G]

theorem trace_extend_eq (F : A → X → R → ℝ) (M : Matrix (U × G) (R × R) ℝ)
    (S : Matrix (R × R) (R × R) ℝ)
    (hS : ∀ r r' s s', (∑ u, ∑ g, M (u,g) (r,s) * M (u,g) (r',s')) = S (r,r') (s,s')) :
    (extend F M * (extend F M)ᵀ).trace = insertKernel F ⬝ᵥ (S *ᵥ insertKernel F) := by
  let D := halfTable F
  let P := D ⊗ₖ D
  let N := P * Mᵀ
  have hN : (extend F M * (extend F M)ᵀ).trace = (N*Nᵀ).trace := by
    rw [trace_gram,trace_gram]
    let e : (((X × X) × U) × (A × A × G)) ≃ (((A × X) × (A × X)) × (U × G)) :=
      { toFun := fun z => (((z.2.1,z.1.1.1),(z.2.2.1,z.1.1.2)),(z.1.2,z.2.2.2))
        invFun := fun z => (((z.1.1.2,z.1.2.2),z.2.1),(z.1.1.1,z.1.2.1,z.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨⟨⟨x,y⟩,u⟩,⟨a,b,g⟩⟩
    simp only [extend,N,P,D,halfTable,Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,
      kroneckerMap_apply,e,Equiv.coe_fn_mk]
  have hGram (r s r' s' : R) : (Mᵀ*M) (r,s) (r',s') = S (r,r') (s,s') := by
    simpa only [Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type] using hS r r' s s'
  rw [hN]
  calc
    _ = ((Mᵀ*M)*(Pᵀ*P)).trace := by
      dsimp only [N]
      rw [transpose_mul,transpose_transpose,Matrix.mul_assoc P,trace_mul_comm P]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      dsimp only [P]
      rw [← kroneckerMap_transpose,← mul_kronecker_mul]
      have hdiag (z : R × R) : ((Mᵀ*M) * ((Dᵀ*D) ⊗ₖ (Dᵀ*D))) z z =
          ∑ w : R × R, S (z.1,w.1) (z.2,w.2) *
            (insertKernel F (w.1,z.1) * insertKernel F (w.2,z.2)) := by
        obtain ⟨r,s⟩ := z
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl ?_
        rintro ⟨r',s'⟩ _
        simp only [hGram,kroneckerMap_apply,D,kernel_gram]
      simp only [Matrix.trace,diag_apply,hdiag,Fintype.sum_prod_type,dotProduct,Matrix.mulVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun s' _ => ?_
      have he (x y : R) : insertKernel F (x,y) = insertKernel F (y,x) := by
        simp only [insertKernel,mul_comm]
      rw [he r' r,he s' s]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
