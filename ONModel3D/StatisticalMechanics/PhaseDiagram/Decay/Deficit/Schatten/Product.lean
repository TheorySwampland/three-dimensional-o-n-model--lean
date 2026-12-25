module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalities

/-! Products, squares and the order for the Schatten norms of finite real matrices,
the background of positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {ι k m n : Type} [Fintype ι] [Fintype k] [Fintype m] [Fintype n] [DecidableEq n]
  {p q r c : ℝ}

omit [DecidableEq n] in
theorem posSemidef_iff {A : Matrix n n ℝ} :
    A.PosSemidef ↔ A.IsHermitian ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [star_trivial]

omit [DecidableEq n] in
theorem dot_transpose_mul (M : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Mᵀ * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

omit [Fintype n] [DecidableEq n] in
theorem posSemidef_transpose_mul (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self M
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [DecidableEq n] in
theorem below_iff {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Below A B ↔ ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Below, posSemidef_iff, and_iff_right (hB.sub hA)]
  refine forall_congr' fun x => ?_
  rw [sub_mulVec, dotProduct_sub, sub_nonneg]

omit [DecidableEq n] in
theorem Below.le {A B : Matrix n n ℝ} (h : Below A B) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  have h1 := (posSemidef_iff.mp h).2 x
  rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at h1

/-- The norm of a positive matrix is a sum over its eigenvalues. -/
theorem norm_rpow_posSemidef (hp : 1 ≤ p) {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    norm p A ^ p = ∑ i, hA.isHermitian.eigenvalues i ^ p := by
  refine norm_rpow_eq hp (bessel_eigenvector _) (bessel_eigenvector _) hA.eigenvalues_nonneg
    (spectral _) fun i => ?_
  rw [mulVec_eigenvector, dotProduct_smul, eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one]

theorem norm_transpose_mul_self (hp : 1 ≤ p) (M : Matrix m n ℝ) :
    norm p (Mᵀ * M) = norm (2*p) M ^ 2 := by
  have hp0 : 0 < p := by linarith
  refine (Real.rpow_left_inj (norm_nonneg p _) (sq_nonneg _) hp0.ne').mp ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _ M), Nat.cast_ofNat,
    norm_rpow_posSemidef hp (posSemidef_transpose_mul M), norm_rpow (p := 2*p) (by linarith)]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.rpow_mul (singular_nonneg M i), Real.rpow_ofNat, singular_sq]
  rfl

theorem norm_mono (hp : 1 ≤ p) {A B : Matrix n n ℝ} (hA : A.PosSemidef) (h : Below A B) :
    norm p A ≤ norm p B := by
  have hp0 : 0 < p := by linarith
  refine (Real.rpow_le_rpow_iff (norm_nonneg p A) (norm_nonneg p B) hp0).mp ?_
  rw [norm_rpow_posSemidef hp hA]
  refine (sum_le_sum fun i _ => ?_).trans (sum_abs_rpow_le hp B
    (bessel_eigenvector hA.isHermitian) (bessel_eigenvector hA.isHermitian))
  refine Real.rpow_le_rpow (hA.eigenvalues_nonneg i) ?_ hp0.le
  refine le_trans ?_ ((h.le _).trans (le_abs_self _))
  rw [mulVec_eigenvector, dotProduct_smul, eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one]

theorem norm_two_sq (M : Matrix m n ℝ) : norm 2 M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  have h := norm_rpow (p := 2) (by norm_num) M
  simp only [Real.rpow_ofNat, singular_sq] at h
  rw [h]
  have h1 := (isHermitian_conjTranspose_mul_self M).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
  rw [← h1, trace, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [conjTranspose_apply, star_trivial, sq]

theorem norm_four_pow (M : Matrix m n ℝ) : norm 4 M ^ 4 = ∑ i, ∑ j, (Mᵀ * M) i j ^ 2 := by
  rw [← norm_two_sq, norm_transpose_mul_self (by norm_num)]
  norm_num
  ring

section Contraction

theorem singular_le_top (M : Matrix m n ℝ) (i : n) : singular M i ≤ top M :=
  le_ciSup (Set.finite_range _).bddAbove i

theorem top_nonneg (M : Matrix m n ℝ) : 0 ≤ top M := Real.iSup_nonneg (singular_nonneg M)

theorem top_le_iff (hc : 0 ≤ c) (M : Matrix m n ℝ) :
    top M ≤ c ↔ Below (Mᵀ * M) (c^2 • 1) := by
  let hA := isHermitian_conjTranspose_mul_self M
  rw [below_iff (posSemidef_transpose_mul M).isHermitian
    (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
  constructor
  · intro h x
    have h1 : x ⬝ᵥ (Mᵀ * M) *ᵥ x = ∑ i, hA.eigenvalues i * (eigenvector hA i ⬝ᵥ x)^2 := by
      have h2 := (congrArg (· * M) (conjTranspose_eq_transpose_of_trivial M)).symm.trans
        (spectral hA)
      conv_lhs => rw [h2, sum_mulVec, dotProduct_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq]
    rw [h1, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
      ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (bessel_eigenvector hA x)
        (sq_nonneg c)))
    rw [← singular_sq]
    exact pow_le_pow_left₀ (singular_nonneg M i) ((singular_le_top M i).trans h) 2
  · intro h
    refine Real.iSup_le (fun i => ?_) hc
    refine abs_le_of_sq_le_sq' ?_ hc |>.2
    have h1 := h (eigenvector hA i)
    rw [smul_mulVec, one_mulVec, dotProduct_smul, eigenvector_dot, ite_eq_left rfl, smul_eq_mul,
      mul_one] at h1
    have h2 := (congrArg (fun A => (A * M) *ᵥ eigenvector hA i)
      (conjTranspose_eq_transpose_of_trivial M)).symm.trans (mulVec_eigenvector hA i)
    rwa [h2, dotProduct_smul, eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one,
      ← singular_sq] at h1

theorem mulVec_dot_le (M : Matrix m n ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ top M ^ 2 * (x ⬝ᵥ x) := by
  have h := ((top_le_iff (top_nonneg M) M).mp le_rfl).le x
  rwa [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h

theorem top_transpose [DecidableEq m] (M : Matrix m n ℝ) : top Mᵀ = top M := by
  have h1 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (M : Matrix m n ℝ) : top Mᵀ ≤ top M := by
    rw [top_le_iff (top_nonneg M), below_iff (posSemidef_transpose_mul _).isHermitian
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
    intro x
    rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    set y := Mᵀ *ᵥ x with hy
    have h2 : y ⬝ᵥ y = x ⬝ᵥ M *ᵥ y := by
      conv_lhs => enter [1]; rw [hy]
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have h3 := dotProduct_self_nonneg' (top M ^ 2 • x - M *ᵥ y)
    have h4 := mulVec_dot_le M y
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (M *ᵥ y) x, ← h2] at h3
    rcases (top_nonneg M).eq_or_lt with h0 | h0
    · rw [← h0] at h4 ⊢
      have h5 : M *ᵥ y = 0 := dotProduct_self_eq_zero.mp
        (le_antisymm (by linarith) (dotProduct_self_nonneg' _))
      rw [h2, h5, dotProduct_zero]
      simp
    · have h5 : 0 < top M ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ h5
      nlinarith
  exact (h1 M).antisymm (by simpa using h1 Mᵀ)

theorem Bessel.mulVec {u : ι → m → ℝ} [DecidableEq m] (hu : Bessel u) {A : Matrix k m ℝ}
    (hA : top A ≤ 1) : Bessel fun i => A *ᵥ u i := by
  classical
  intro x
  have h1 (i : ι) : (A *ᵥ u i) ⬝ᵥ x = u i ⬝ᵥ Aᵀ *ᵥ x := by
    rw [mulVec_transpose, dotProduct_comm (u i), ← dotProduct_mulVec, dotProduct_comm]
  simp only [h1]
  refine (hu _).trans ((mulVec_dot_le Aᵀ x).trans ?_)
  rw [top_transpose]
  exact mul_le_of_le_one_left (dotProduct_self_nonneg' x) (pow_le_one₀ (top_nonneg A) hA)

theorem top_smul_le (c : ℝ) (M : Matrix m n ℝ) : top (c • M) ≤ |c| * top M := by
  rw [top_le_iff (mul_nonneg (abs_nonneg c) (top_nonneg M)),
    below_iff (posSemidef_transpose_mul _).isHermitian
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
  intro x
  rw [dot_transpose_mul, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (mulVec_dot_le M x) (sq_nonneg c)]

theorem norm_mul_le_top [DecidableEq m] (hp : 1 < p) (A : Matrix k m ℝ) (B : Matrix m n ℝ) :
    norm p (A * B) ≤ top A * norm p B := by
  rcases (top_nonneg A).eq_or_lt with h0 | h0
  · have h : A * B = 0 := by
      refine Matrix.ext fun i j => ?_
      have h1 := mulVec_dot_le A (fun l => B l j)
      rw [← h0, zero_pow two_ne_zero, zero_mul] at h1
      exact congrFun (dotProduct_self_eq_zero.mp (h1.antisymm (dotProduct_self_nonneg' _))) i
    rw [h, norm_zero hp, ← h0, zero_mul]
  · have h1 : top ((top A)⁻¹ • A) ≤ 1 := (top_smul_le _ A).trans_eq (by
      rw [abs_inv, abs_of_pos h0, inv_mul_cancel₀ h0.ne'])
    have hp0 : 0 < p := by linarith
    obtain ⟨u,v,hu,hv,h,-⟩ := exists_svd B
    have h2 : norm p (((top A)⁻¹ • A) * B) ≤ norm p B := by
      refine (Real.rpow_le_rpow_iff (norm_nonneg p _) (norm_nonneg p B) hp0).mp ?_
      rw [norm_rpow hp0 B]
      refine norm_rpow_le hp.le (hu.mulVec h1) hv (singular_nonneg B) ?_
      conv_lhs => rw [h, Matrix.mul_sum]
      exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul, mul_vecMulVec]
    rw [Matrix.smul_mul, norm_smul hp, abs_inv, abs_of_pos h0] at h2
    rwa [← inv_mul_le_iff₀ h0]

theorem norm_mul_top_le [DecidableEq m] (hp : 1 < p) (A : Matrix k m ℝ) (B : Matrix m n ℝ) :
    norm p (A * B) ≤ norm p A * top B := by
  classical
  rw [← norm_transpose hp.le, transpose_mul, mul_comm, ← norm_transpose hp.le A, ← top_transpose B]
  exact norm_mul_le_top hp Bᵀ Aᵀ

theorem top_le_norm (hp : 1 ≤ p) (M : Matrix m n ℝ) : top M ≤ norm p M := by
  have hp0 : 0 < p := by linarith
  refine Real.iSup_le (fun i => ?_) (norm_nonneg p M)
  refine (Real.rpow_le_rpow_iff (singular_nonneg M i) (norm_nonneg p M) hp0).mp ?_
  rw [norm_rpow hp0]
  exact single_le_sum (f := fun i => singular M i ^ p)
    (fun j _ => Real.rpow_nonneg (singular_nonneg M j) p) (mem_univ i)

end Contraction

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
