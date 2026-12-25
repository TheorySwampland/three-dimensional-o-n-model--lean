module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Bessel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Singular value decompositions of finite real matrices, Hölder's inequality and
duality for the Schatten norms, the background of positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n] {p q K : ℝ}

theorem singular_nonneg (M : Matrix m n ℝ) (i : n) : 0 ≤ singular M i := Real.sqrt_nonneg _

theorem singular_sq (M : Matrix m n ℝ) (i : n) :
    singular M i ^ 2 = (isHermitian_conjTranspose_mul_self M).eigenvalues i :=
  Real.sq_sqrt ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i)

theorem norm_nonneg (p : ℝ) (M : Matrix m n ℝ) : 0 ≤ norm p M :=
  Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (singular_nonneg M i) _) _

theorem norm_rpow (hp : 0 < p) (M : Matrix m n ℝ) : norm p M ^ p = ∑ i, singular M i ^ p := by
  rw [norm, one_div, Real.rpow_inv_rpow
    (sum_nonneg fun i _ => Real.rpow_nonneg (singular_nonneg M i) _) hp.ne']

/-- The singular value decomposition. -/
theorem exists_svd (M : Matrix m n ℝ) : ∃ (u : n → m → ℝ) (v : n → n → ℝ), Bessel u ∧ Bessel v ∧
    M = ∑ i, singular M i • vecMulVec (u i) (v i) ∧ ∀ i, singular M i = u i ⬝ᵥ M *ᵥ v i := by
  let hA := isHermitian_conjTranspose_mul_self M
  let v := eigenvector hA
  have h1 (i j : n) : (M *ᵥ v i) ⬝ᵥ (M *ᵥ v j) = if i = j then singular M i ^ 2 else 0 := by
    have h : (M *ᵥ v i) ⬝ᵥ (M *ᵥ v j) = v i ⬝ᵥ (Mᴴ * M) *ᵥ v j := by
      rw [← mulVec_mulVec, dotProduct_mulVec (v i), conjTranspose_eq_transpose_of_trivial,
        vecMul_transpose]
    rw [h, mulVec_eigenvector hA, dotProduct_smul, eigenvector_dot hA, singular_sq]
    split_ifs with hij
    · rw [hij, smul_eq_mul, mul_one]
    · rw [smul_zero]
  have h2 (i : n) : singular M i • ((singular M i)⁻¹ • (M *ᵥ v i)) = M *ᵥ v i := by
    by_cases h : singular M i = 0
    · have h3 := h1 i i
      rw [ite_eq_left rfl, h, zero_pow two_ne_zero, dotProduct_self_eq_zero] at h3
      rw [h3, smul_zero, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  refine ⟨fun i => (singular M i)⁻¹ • (M *ᵥ v i), v, bessel_of_orthogonal (fun i j h => ?_)
    (fun i => ?_), bessel_eigenvector hA, ?_, fun i => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, h1, ite_eq_right h, smul_zero, smul_zero]
  · rw [smul_dotProduct, dotProduct_smul, h1, ite_eq_left rfl, smul_eq_mul, smul_eq_mul]
    by_cases h : singular M i = 0
    · simp [h]
    · exact le_of_eq (by field_simp)
  · conv_lhs => rw [eq_sum_eigenvector hA M]
    exact sum_congr rfl fun i _ => by rw [← smul_vecMulVec, h2]
  · rw [smul_dotProduct, h1, ite_eq_left rfl, smul_eq_mul]
    by_cases h : singular M i = 0
    · simp [h]
    · field_simp

/-- Any decomposition along two Bessel systems bounds the Schatten norm. -/
theorem norm_rpow_le (hp : 1 ≤ p) {M : Matrix m n ℝ} {u : ι → m → ℝ} {v : ι → n → ℝ} {c : ι → ℝ}
    (hu : Bessel u) (hv : Bessel v) (hc : ∀ i, 0 ≤ c i)
    (h : M = ∑ i, c i • vecMulVec (u i) (v i)) : norm p M ^ p ≤ ∑ i, c i ^ p := by
  obtain ⟨x,y,hx,hy,-,h1⟩ := exists_svd M
  rw [norm_rpow (by linarith)]
  refine (sum_le_sum fun i _ => ?_).trans (sum_pairing_rpow_le hp hx hy hu hv hc)
  rw [← h, ← h1, abs_of_nonneg (singular_nonneg M i)]

/-- The diagonal of a matrix between two Bessel systems. -/
theorem sum_abs_rpow_le (hp : 1 ≤ p) (M : Matrix m n ℝ) {u : ι → m → ℝ} {v : ι → n → ℝ}
    (hu : Bessel u) (hv : Bessel v) : ∑ i, |u i ⬝ᵥ M *ᵥ v i| ^ p ≤ norm p M ^ p := by
  obtain ⟨x,y,hx,hy,h,-⟩ := exists_svd M
  rw [norm_rpow (by linarith)]
  conv_lhs => rw [h]
  exact sum_pairing_rpow_le hp hu hv hx hy (singular_nonneg M)

theorem norm_rpow_eq (hp : 1 ≤ p) {M : Matrix m n ℝ} {u : ι → m → ℝ} {v : ι → n → ℝ} {c : ι → ℝ}
    (hu : Bessel u) (hv : Bessel v) (hc : ∀ i, 0 ≤ c i)
    (h : M = ∑ i, c i • vecMulVec (u i) (v i)) (h' : ∀ i, c i = u i ⬝ᵥ M *ᵥ v i) :
    norm p M ^ p = ∑ i, c i ^ p := by
  refine (norm_rpow_le hp hu hv hc h).antisymm ((sum_le_sum fun i _ => ?_).trans
    (sum_abs_rpow_le hp M hu hv))
  rw [← h', abs_of_nonneg (hc i)]

omit [DecidableEq n] in
theorem trace_transpose_mul_vecMulVec (B : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    trace ((vecMulVec x y)ᵀ * B) = x ⬝ᵥ B *ᵥ y := by
  rw [transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]

omit [DecidableEq n] in
theorem trace_decomposition (B : Matrix m n ℝ) (c : ι → ℝ) (u : ι → m → ℝ) (v : ι → n → ℝ) :
    trace ((∑ i, c i • vecMulVec (u i) (v i))ᵀ * B) = ∑ i, c i * (u i ⬝ᵥ B *ᵥ v i) := by
  rw [transpose_sum, Matrix.sum_mul, trace_sum]
  exact sum_congr rfl fun i _ => by
    rw [transpose_smul, Matrix.smul_mul, trace_smul, trace_transpose_mul_vecMulVec, smul_eq_mul]

/-- Hölder's inequality for the trace. -/
theorem abs_trace_le (h : p.HolderConjugate q) (A B : Matrix m n ℝ) :
    |trace (Aᵀ * B)| ≤ norm p A * norm q B := by
  obtain ⟨u,v,hu,hv,hA,-⟩ := exists_svd A
  conv_lhs => rw [hA, trace_decomposition]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (singular_nonneg A _)]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg _ h (fun i _ => singular_nonneg A i)
    fun i _ => abs_nonneg _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg p A))
  rw [one_div]
  refine (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    (sum_abs_rpow_le h.symm.lt.le B hu hv) (inv_nonneg.mpr h.symm.nonneg)).trans_eq ?_
  exact Real.rpow_rpow_inv (norm_nonneg q B) h.symm.ne_zero

/-- A matrix which attains the duality. -/
theorem exists_dual (h : p.HolderConjugate q) (M : Matrix m n ℝ) : ∃ D : Matrix m n ℝ,
    trace (Dᵀ * M) = norm p M ^ p ∧ norm q D ≤ norm p M ^ (p-1) := by
  obtain ⟨u,v,hu,hv,-,h1⟩ := exists_svd M
  refine ⟨∑ i, singular M i ^ (p-1) • vecMulVec (u i) (v i), ?_, ?_⟩
  · rw [trace_decomposition, norm_rpow h.pos]
    refine sum_congr rfl fun i _ => ?_
    rw [← h1, ← Real.rpow_add_one' (singular_nonneg M i) (by linarith [h.pos]), sub_add_cancel]
  · have h2 := norm_rpow_le h.symm.lt.le hu hv
      (fun i => Real.rpow_nonneg (singular_nonneg M i) (p-1)) rfl
    simp only [← Real.rpow_mul (singular_nonneg M _), h.sub_one_mul_conj] at h2
    rw [← norm_rpow h.pos] at h2
    have h3 : norm p M ^ p = (norm p M ^ (p-1)) ^ q := by
      rw [← Real.rpow_mul (norm_nonneg p M), h.sub_one_mul_conj]
    rw [h3] at h2
    exact (Real.rpow_le_rpow_iff (norm_nonneg q _) (Real.rpow_nonneg (norm_nonneg p M) _)
      h.symm.pos).mp h2

theorem norm_le_of_dual (h : p.HolderConjugate q) {M : Matrix m n ℝ} (hK : 0 ≤ K)
    (H : ∀ D : Matrix m n ℝ, trace (Dᵀ * M) ≤ K * norm q D) : norm p M ≤ K := by
  obtain ⟨D,h1,h2⟩ := exists_dual h M
  rcases (norm_nonneg p M).eq_or_lt with h0 | h0
  · rwa [← h0]
  · have h3 := (h1.symm.trans_le (H D)).trans (mul_le_mul_of_nonneg_left h2 hK)
    have h4 : norm p M ^ p = norm p M * norm p M ^ (p-1) := by
      rw [← Real.rpow_one_add' h0.le (by linarith [h.pos]), add_sub_cancel]
    rw [h4] at h3
    exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos h0 _)

theorem norm_add_le (hp : 1 < p) (A B : Matrix m n ℝ) : norm p (A + B) ≤ norm p A + norm p B := by
  have h := Real.HolderConjugate.conjExponent hp
  refine norm_le_of_dual h (add_nonneg (norm_nonneg p A) (norm_nonneg p B)) fun D => ?_
  rw [Matrix.mul_add, trace_add, add_mul]
  have h1 (A : Matrix m n ℝ) : trace (Dᵀ * A) ≤ norm p A * norm p.conjExponent D := by
    rw [mul_comm]; exact (le_abs_self _).trans (abs_trace_le h.symm D A)
  exact add_le_add (h1 A) (h1 B)

theorem norm_zero (hp : 1 < p) : norm p (0 : Matrix m n ℝ) = 0 :=
  (norm_le_of_dual (Real.HolderConjugate.conjExponent hp) le_rfl fun D => by simp).antisymm
    (norm_nonneg p _)

theorem norm_smul (hp : 1 < p) (c : ℝ) (M : Matrix m n ℝ) : norm p (c • M) = |c| * norm p M := by
  have h := Real.HolderConjugate.conjExponent hp
  have h1 (c : ℝ) (M : Matrix m n ℝ) : norm p (c • M) ≤ |c| * norm p M := by
    refine norm_le_of_dual h (mul_nonneg (abs_nonneg c) (norm_nonneg p M)) fun D => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm (norm p M)]
    exact mul_le_mul_of_nonneg_left (abs_trace_le h.symm D M) (abs_nonneg c)
  refine (h1 c M).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]; exact norm_nonneg p _
  · have h2 := h1 c⁻¹ (c • M)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h2
    rwa [← le_inv_mul_iff₀ (abs_pos.mpr hc)]

theorem norm_neg (hp : 1 < p) (M : Matrix m n ℝ) : norm p (-M) = norm p M := by
  rw [← neg_one_smul ℝ M, norm_smul hp, abs_neg, abs_one, one_mul]

theorem norm_sub_le (hp : 1 < p) (A B : Matrix m n ℝ) : norm p (A - B) ≤ norm p A + norm p B := by
  rw [sub_eq_add_neg, ← norm_neg hp B]
  exact norm_add_le hp A (-B)

theorem norm_sum_le {ι : Type} (hp : 1 < p) (s : Finset ι) (A : ι → Matrix m n ℝ) :
    norm p (∑ i ∈ s, A i) ≤ ∑ i ∈ s, norm p (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_zero hp]
  | insert i s hi h =>
    rw [sum_insert hi, sum_insert hi]
    exact (norm_add_le hp _ _).trans (add_le_add le_rfl h)

theorem norm_transpose [DecidableEq m] (hp : 1 ≤ p) (M : Matrix m n ℝ) :
    norm p Mᵀ = norm p M := by
  have hp0 : 0 < p := by linarith
  obtain ⟨u,v,hu,hv,h,h'⟩ := exists_svd M
  refine (Real.rpow_left_inj (norm_nonneg p _) (norm_nonneg p _) hp0.ne').mp ?_
  rw [norm_rpow hp0 M]
  refine norm_rpow_eq hp hv hu (singular_nonneg M) ?_ fun i => ?_
  · conv_lhs => rw [h, transpose_sum]
    exact sum_congr rfl fun i _ => by rw [transpose_smul, transpose_vecMulVec]
  · rw [h' i, mulVec_transpose, dotProduct_comm (v i), ← dotProduct_mulVec]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
