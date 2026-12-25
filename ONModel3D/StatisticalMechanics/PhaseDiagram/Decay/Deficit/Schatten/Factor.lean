module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Function
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalities

/-! Hölder's inequality for products, the factorization of a dominated matrix and the
algebra of the order of symmetric matrices, the background of positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {a b k m n : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype m] [Fintype n]
  [DecidableEq n] {p q r : ℝ}

section Order

variable {A B C D : Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] in
theorem Below.refl (A : Matrix n n ℝ) : Below A A := by
  rw [Below, sub_self]; exact PosSemidef.zero

omit [Fintype n] [DecidableEq n] in
theorem Below.trans (h : Below A B) (h' : Below B C) : Below A C := by
  have h1 := PosSemidef.add h h'
  rwa [Below, ← sub_add_sub_cancel' B A C]

omit [Fintype n] [DecidableEq n] in
theorem Below.add (h : Below A B) (h' : Below C D) : Below (A + C) (B + D) := by
  have h1 := PosSemidef.add h h'
  rwa [Below, add_sub_add_comm]

omit [Fintype n] [DecidableEq n] in
theorem Below.sum {ι : Type} {s : Finset ι} {A B : ι → Matrix n n ℝ}
    (h : ∀ i ∈ s, Below (A i) (B i)) : Below (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  rw [Below, ← sum_sub_distrib]
  exact posSemidef_sum s h

omit [Fintype n] [DecidableEq n] in
theorem Below.smul {c : ℝ} (hc : 0 ≤ c) (h : Below A B) : Below (c • A) (c • B) := by
  rw [Below, ← smul_sub]
  exact PosSemidef.smul h hc

omit [Fintype n] [DecidableEq n] in
theorem below_zero (h : A.PosSemidef) : Below 0 A := by rwa [Below, sub_zero]

omit [Fintype m] [DecidableEq n] in
theorem Below.conj (h : Below A B) (X : Matrix n m ℝ) : Below (Xᵀ * A * X) (Xᵀ * B * X) := by
  have h1 := PosSemidef.conjTranspose_mul_mul_same h X
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at h1

theorem trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  obtain ⟨W,hW,rfl⟩ := exists_root hA
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have h := PosSemidef.conjTranspose_mul_mul_same hB W
  rw [conjTranspose_eq_transpose_of_trivial, posSemidef_transpose hW] at h
  exact h.trace_nonneg

theorem Below.trace_mul_le (h : Below A B) (hC : C.PosSemidef) :
    trace (A * C) ≤ trace (B * C) := by
  have h1 := trace_mul_nonneg h hC
  rwa [Matrix.sub_mul, trace_sub, sub_nonneg] at h1

end Order

theorem sum_dot_rpow_le {ι : Type} [Fintype ι] (hq : 2 ≤ q) (B : Matrix m n ℝ) {v : ι → n → ℝ}
    (hv : Bessel v) : ∑ i, √((B *ᵥ v i) ⬝ᵥ (B *ᵥ v i)) ^ q ≤ norm q B ^ q := by
  have h := sum_abs_rpow_le (p := q/2) (by linarith) (Bᵀ * B) hv hv
  rw [norm_transpose_mul_self (by linarith), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _ B), Nat.cast_ofNat, mul_div_cancel₀ q two_ne_zero] at h
  refine (sum_le_sum fun i _ => le_of_eq ?_).trans h
  rw [dot_transpose_mul, abs_of_nonneg (dotProduct_self_nonneg' _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (dotProduct_self_nonneg' _)]
  ring_nf

theorem dot_le_sqrt (x y : m → ℝ) : x ⬝ᵥ y ≤ √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  rw [← Real.sqrt_mul (dotProduct_self_nonneg' x)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sum_mul_sq_le_sq_mul_sq univ x y
  simpa only [dotProduct, sq] using h

/-- Hölder's inequality for a product. -/
theorem norm_mul_le [DecidableEq m] (hp : 2 ≤ p) (hq : 2 ≤ q) (h : 1/r = 1/p + 1/q)
    (A : Matrix k m ℝ) (B : Matrix m n ℝ) : norm r (A * B) ≤ norm p A * norm q B := by
  classical
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by
    have : 0 < 1/r := by rw [h]; positivity
    exact one_div_pos.mp this
  have hr1 : 1 ≤ r := by
    have h1 : 1/p ≤ 1/2 := one_div_le_one_div_of_le two_pos hp
    have h2 : 1/q ≤ 1/2 := one_div_le_one_div_of_le two_pos hq
    refine (inv_le_one₀ hr0).mp ?_
    rw [← one_div]
    linarith
  obtain ⟨u,v,hu,hv,-,h1⟩ := exists_svd (A * B)
  let α : n → ℝ := fun i => √((Aᵀ *ᵥ u i) ⬝ᵥ (Aᵀ *ᵥ u i))
  let β : n → ℝ := fun i => √((B *ᵥ v i) ⬝ᵥ (B *ᵥ v i))
  have hα (i : n) : 0 ≤ α i := Real.sqrt_nonneg _
  have hβ (i : n) : 0 ≤ β i := Real.sqrt_nonneg _
  have h2 (i : n) : singular (A * B) i ≤ α i * β i := by
    rw [h1, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact dot_le_sqrt _ _
  have hc : (p/r).HolderConjugate (q/r) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [one_lt_div hr0]
      refine (one_div_lt_one_div hp0 hr0).mp ?_
      rw [h]
      have : 0 < 1/q := by positivity
      linarith
    · rw [inv_div, inv_div, div_eq_mul_one_div r p, div_eq_mul_one_div r q, ← mul_add, ← h]
      field_simp
  refine (Real.rpow_le_rpow_iff (norm_nonneg r _)
    (mul_nonneg (norm_nonneg p A) (norm_nonneg q B)) hr0).mp ?_
  rw [norm_rpow hr0, Real.mul_rpow (norm_nonneg p A) (norm_nonneg q B)]
  have h3 (s : ℝ) (x : ℝ) (hx : 0 ≤ x) : (x ^ r) ^ (s/r) = x ^ s := by
    rw [← Real.rpow_mul hx, mul_div_cancel₀ s hr0.ne']
  calc _ ≤ ∑ i, α i ^ r * β i ^ r := sum_le_sum fun i _ => by
        rw [← Real.mul_rpow (hα i) (hβ i)]
        exact Real.rpow_le_rpow (singular_nonneg _ i) (h2 i) hr0.le
    _ ≤ (∑ i, (α i ^ r) ^ (p/r)) ^ (1/(p/r)) * (∑ i, (β i ^ r) ^ (q/r)) ^ (1/(q/r)) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg _ hc (fun i _ => Real.rpow_nonneg (hα i) r)
        fun i _ => Real.rpow_nonneg (hβ i) r
    _ ≤ (norm p A ^ p) ^ (1/(p/r)) * (norm q B ^ q) ^ (1/(q/r)) := by
      simp only [h3 _ _ (hα _), h3 _ _ (hβ _)]
      have h4 := sum_dot_rpow_le hp Aᵀ hu
      rw [norm_transpose (by linarith)] at h4
      have h5 := sum_dot_rpow_le hq B hv
      refine mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hα i) p)
        h4 (by positivity)) (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hβ i) q)
        h5 (by positivity)) (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hβ i) q) _)
        (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg p A) p) _)
    _ = _ := by
      rw [← Real.rpow_mul (norm_nonneg p A), ← Real.rpow_mul (norm_nonneg q B)]
      congr 2 <;> field_simp

/-- A matrix with a dominated square factors through a contraction. -/
theorem exists_factor [DecidableEq b] {R : Matrix a n ℝ} {S : Matrix b n ℝ}
    (h : Below (Rᵀ * R) (Sᵀ * S)) : ∃ K : Matrix a b ℝ, Below (Kᵀ * K) 1 ∧ R = K * S := by
  have hG := posSemidef_transpose_mul S
  let hA := hG.isHermitian
  let P := func hA fun x => x⁻¹
  have hPt : Pᵀ = P := func_transpose hA
  have hG' : func hA (fun x => x) = Sᵀ * S := func_id hA
  have hGPG : Sᵀ * S * P * (Sᵀ * S) = Sᵀ * S := by
    conv_lhs => rw [← hG']
    rw [func_mul, func_mul]
    conv_rhs => rw [← hG']
    refine func_congr hA fun i => ?_
    rcases eq_or_ne (hA.eigenvalues i) 0 with h0 | h0
    · rw [h0]; simp
    · rw [mul_inv_cancel₀ h0, one_mul]
  have hPGP : P * (Sᵀ * S) * P = P := by
    conv_lhs => rw [← hG']
    rw [func_mul, func_mul]
    refine func_congr hA fun i => ?_
    rcases eq_or_ne (hA.eigenvalues i) 0 with h0 | h0
    · rw [h0]; simp
    · rw [inv_mul_cancel₀ h0, one_mul]
  have hle (x : n → ℝ) : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) ≤ (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    rw [← dot_transpose_mul, ← dot_transpose_mul]; exact h.le x
  refine ⟨R * P * Sᵀ, ?_, ?_⟩
  · rw [below_iff (posSemidef_transpose_mul _).isHermitian isHermitian_one]
    intro x
    rw [dot_transpose_mul, one_mulVec, Matrix.mul_assoc, ← mulVec_mulVec]
    refine (hle _).trans ?_
    rw [mulVec_mulVec]
    have h1 : (S * (P * Sᵀ))ᵀ * (S * (P * Sᵀ)) = S * (P * Sᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hPt]
      calc _ = S * (P * (Sᵀ * S) * P) * Sᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPGP, Matrix.mul_assoc]
    set Q := S * (P * Sᵀ)
    have h2 : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ Q *ᵥ x := by rw [← dot_transpose_mul, h1]
    have h3 := dotProduct_self_nonneg' (x - Q *ᵥ x)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (Q *ᵥ x) x, h2] at h3
    rw [h2]
    linarith
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    set x : n → ℝ := Pi.single j 1
    have h1 : S *ᵥ (x - (P * (Sᵀ * S)) *ᵥ x) = 0 := by
      refine dotProduct_self_eq_zero.mp ?_
      have h4 : Sᵀ * S * (P * (Sᵀ * S)) = Sᵀ * S := by rw [← Matrix.mul_assoc, hGPG]
      rw [← dot_transpose_mul, mulVec_sub, mulVec_mulVec, h4, sub_self, dotProduct_zero]
    have h2 := hle (x - (P * (Sᵀ * S)) *ᵥ x)
    rw [h1, dotProduct_zero] at h2
    have h3 := dotProduct_self_eq_zero.mp (h2.antisymm (dotProduct_self_nonneg' _))
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at h3
    rw [h3]
    simp only [Matrix.mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
