module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract

/-! Keep the order of outer and inner labels visible in the product
of the two duals with a differentiated endpoint pairing. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Network Network.Flow
open scoped Matrix Classical

variable {κ K : Type} [CommRing K] [Algebra ℝ K]
    (F : Network.Flow.Frame κ)
local notation "I" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count

def outerMatrix (K : Type) [CommRing K] [Algebra ℝ K] : Matrix κ (Fin F.ends.count) K :=
  Matrix.of fun i c => algebraMap ℝ K (F.ends.left i c)

def innerMatrix (K : Type) [CommRing K] [Algebra ℝ K] : Matrix κ (Fin F.ends.count) K :=
  Matrix.of fun i c => algebraMap ℝ K (F.ends.right i c)

def endpoint (Z : P → K) : Matrix κ κ K :=
  outerMatrix F K * (Matrix.of (fun i j => Z (i,j)) * (innerMatrix F K)ᵀ)

theorem endpoint_apply (Z : P → K) (i j : κ) :
    endpoint F Z i j =
      ∑ p : P, algebraMap ℝ K (F.ends.left i p.1 * F.ends.right j p.2) * Z p := by
  simp only [endpoint,Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum,map_mul,
    Matrix.of_apply,Matrix.transpose_apply,outerMatrix,innerMatrix]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

variable [Fintype κ]

theorem contract_matrix (D : Matrix κ κ K) (q : P) :
    Chain.clamp F D q = ((outerMatrix F K)ᵀ * (Dᵀ * innerMatrix F K)) q.1 q.2 := by
  simp only [Chain.clamp,Matrix.mul_apply,Matrix.transpose_apply,outerMatrix,innerMatrix,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem contracted (D : Matrix κ κ K) (Z : P → K) (q : P) :
    Chain.clamp F (D * endpoint F Z * D) q =
      ∑ p : P, Chain.clamp F D (p.1,q.2) * Chain.clamp F D (q.1,p.2) * Z p := by
  let C := (outerMatrix F K)ᵀ * (Dᵀ * innerMatrix F K)
  let H : Matrix I I K := Matrix.of fun i j => Z (i,j)
  have he : (outerMatrix F K)ᵀ * ((D * endpoint F Z * D)ᵀ * innerMatrix F K) =
      C * Hᵀ * C := by
    simp only [C,H,endpoint,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [contract_matrix,he,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contract_matrix,contract_matrix]
  change C q.1 j * Z (i,j) * C i q.2 = C i q.2 * C q.1 j * Z (i,j)
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
