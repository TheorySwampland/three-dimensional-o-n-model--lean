module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Submatrix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Matrix

/-! Tensor products and compressions of common upper bounds, slow/cap.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Matrix Schatten Table.Partition

open scoped Kronecker

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {p : ℝ} {A A' : Matrix m m ℝ} {B B' : Matrix n n ℝ}

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem tensor_le (hA : A.PosSemidef) (hB : B'.PosSemidef) (h : Below A A') (k : Below B B') :
    Below (A ⊗ₖ B) (A' ⊗ₖ B') := by
  have e : A' ⊗ₖ B' - A ⊗ₖ B = (A' - A) ⊗ₖ B' + A ⊗ₖ (B' - B) := by
    ext x y
    simp only [Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
    ring
  rw [Below,e]
  exact ((show (A' - A).PosSemidef from h).kronecker hB).add (hA.kronecker k)

/-- Multiplicativity in the direction needed for upper bounds. -/
theorem norm_tensor_le (hp : 1 ≤ p) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Schatten.norm p (A ⊗ₖ B) ≤ Schatten.norm p A * Schatten.norm p B := by
  let x := eigenvector hA.isHermitian
  let y := eigenvector hB.isHermitian
  let z (i j : m × n) := x i.1 j.1 * y i.2 j.2
  let c (i : m × n) := hA.isHermitian.eigenvalues i.1 * hB.isHermitian.eigenvalues i.2
  have hd (i j) : z i ⬝ᵥ z j = (x i.1 ⬝ᵥ x j.1) * (y i.2 ⬝ᵥ y j.2) := by
    simp only [dotProduct,Fintype.sum_prod_type,sum_mul_sum,z]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hz : Bessel z := by
    refine bessel_of_orthogonal (fun i j hij => ?_) fun i => ?_
    · rw [hd]
      simp only [x,y,eigenvector_dot]
      split_ifs with he hf <;> simp
      exact absurd (Prod.ext he hf) hij
    rw [hd]
    simp [x,y,eigenvector_dot]
  have he : A ⊗ₖ B = ∑ i, c i • vecMulVec (z i) (z i) := by
    ext a b
    have e₁ : A a.1 b.1 = ∑ i, hA.isHermitian.eigenvalues i * (x i a.1 * x i b.1) := by
      simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,x] using
        congrArg (fun M : Matrix m m ℝ => M a.1 b.1) (spectral hA.isHermitian)
    have e₂ : B a.2 b.2 = ∑ i, hB.isHermitian.eigenvalues i * (y i a.2 * y i b.2) := by
      simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,y] using
        congrArg (fun M : Matrix n n ℝ => M a.2 b.2) (spectral hB.isHermitian)
    simp only [kroneckerMap_apply,e₁,e₂,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,Fintype.sum_prod_type,sum_mul_sum,z,c]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hp' : 0 < p := by linarith
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _ _) (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))
    hp',Real.mul_rpow (norm_nonneg _ _) (norm_nonneg _ _),norm_rpow_posSemidef hp hA,
    norm_rpow_posSemidef hp hB,sum_mul_sum]
  refine (norm_rpow_le hp hz hz
    (fun i => mul_nonneg (hA.eigenvalues_nonneg i.1) (hB.eigenvalues_nonneg i.2)) he).trans_eq ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    Real.mul_rpow (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)

omit [Fintype n] [DecidableEq n] in
theorem outer_pos (f : n → ℝ) : (vecMulVec f f).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star f

theorem norm_outer (hp : 1 ≤ p) (f : n → ℝ) : Schatten.norm p (vecMulVec f f) = size f ^ 2 := by
  let M : Matrix n Unit ℝ := Matrix.of fun i _ => f i
  have he : vecMulVec f f = M * Mᵀ := by
    ext a b
    simp [M,Matrix.mul_apply,vecMulVec_apply]
  have hc {t : ℝ} (ht : 0 < t) : Schatten.norm t M = singular M () := by
    rw [Schatten.norm,univ_unique,sum_singleton,one_div,
      Real.rpow_rpow_inv (singular_nonneg _ _) ht.ne']
  rw [he]
  have h := norm_transpose_mul_self hp Mᵀ
  rw [transpose_transpose,Schatten.norm_transpose (by linarith),hc (by linarith)] at h
  rw [h,← hc (by norm_num : (0:ℝ) < 2),norm_two_sq,size_sq]
  simp [M]

omit [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] in
theorem sub_le {f : n → m} (h : Below A A') :
    Below (A.submatrix f f) (A'.submatrix f f) := by
  exact (show (A'-A).PosSemidef from h).submatrix f

theorem diagonal_le {f : n → ℝ} (hf : ∀ i, |f i| ≤ 1) : top (diagonal f) ≤ 1 := by
  refine top_le_of_dot zero_le_one fun x => ?_
  simp only [one_pow,one_mul,dotProduct,mulVec_diagonal]
  refine sum_le_sum fun i _ => ?_
  rw [← sq,mul_pow,← sq (x i)]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf i))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
