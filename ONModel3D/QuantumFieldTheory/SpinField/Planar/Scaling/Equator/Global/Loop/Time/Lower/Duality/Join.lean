module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Trial

/-! Exact splitting of the signed trial at the middle physical time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open scoped Kronecker Matrix

variable {I J S R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

open Light.Slab.Cancellation (offsets mem_offsets)

variable [Fintype S]

/-- The inner half-path tables retain the entire signed sum. -/
def response (A B : ℕ → S → Matrix I I ℂ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (m L : ℕ) (a : S × S) : Matrix I I ℂ :=
  ∑ j ∈ offsets m, p (Pi.single j 1) •
    (A (early L j) a.1 * (B (late L j) a.2)ᵀ)

omit [DecidableEq J] in
private theorem insert (U V : S → Matrix I I ℂ) (N : S → Matrix J J ℂ)
    (hN : ∀ a, (N a)ᴴ = (N a)ᵀ) (Y : Matrix J J ℂ) :
    (∑ a, U a ⊗ₖ N a) * ((1 : Matrix I I ℂ) ⊗ₖ Y) * (∑ a, V a ⊗ₖ N a)ᵀ =
      ∑ a : S × S, (U a.1 * (V a.2)ᵀ) ⊗ₖ (N a.1 * Y * (N a.2)ᴴ) := by
  rw [Fintype.sum_prod_type,transpose_sum,Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum, ← kroneckerMap_transpose, ← mul_kronecker_mul,
    Matrix.mul_one, hN]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem coeff_sum (f : ℤ → Matrix I I ℂ) (Y : Matrix J J ℂ)
    (s : Finset ℤ) (p : ℤ → ℂ) :
    (∑ i ∈ s, p i • f i) ⊗ₖ Y = ∑ i ∈ s, p i • (f i ⊗ₖ Y) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  simp only [kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- Split the actual time segment only once. The exterior carries one
central observation, independent of the displacement. -/
theorem trial_split (K X : Matrix (I × J) (I × J) ℂ) (Y : Matrix J J ℂ)
    (hK : Kᵀ = K) (hc : Commute X ((1 : Matrix I I ℂ) ⊗ₖ Y))
    (A B : ℕ → S → Matrix I I ℂ) (N : S → Matrix J J ℂ)
    (hN : ∀ a, (N a)ᴴ = (N a)ᵀ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (m L : ℕ) (hL : 100*m < L)
    (hA : ∀ t, ∑ a, A t a ⊗ₖ N a = marked K (X*K) t (2*L))
    (hB : ∀ t, ∑ a, B t a ⊗ₖ N a = marked K (X*K)ᵀ t (2*L)) :
    trial K X ((1 : Matrix I I ℂ) ⊗ₖ Y) p m L =
      ∑ a : S × S, response A B p m L a ⊗ₖ (N a.1 * Y * (N a.2)ᴴ) := by
  simp only [trial,response,coeff_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.smul_sum, ← insert _ _ N hN, hA, hB,
    marked_trial K X _ hK hc ((mem_offsets.mp hj).trans_lt hL)]

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
