module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Triangle.Interpolate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor

/-! Nested truncations are bounded in every Schatten norm with an exponent above one,
slow/triangle.md (1), by interpolation, squares and duality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

/-- The number `K` bounds every nested truncation in the norm with the exponent `p`. -/
def Triangular (p K : ℝ) : Prop := 0 ≤ K ∧ ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
  {r : m → n → Prop} (_ : Nested r) (M : Matrix m n ℝ), norm p (mask r M) ≤ K * norm p M

variable {ι κ m n : Type} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n] {p q K : ℝ}

omit [Fintype m] [Fintype n] in
theorem mask_of_pos {r : m → n → Prop} (M : Matrix m n ℝ) {x : m} {i : n} (h : r x i) :
    mask r M x i = M x i := by rw [mask, of_apply, ite_eq_left h]

omit [Fintype m] [Fintype n] in
theorem mask_of_neg {r : m → n → Prop} (M : Matrix m n ℝ) {x : m} {i : n} (h : ¬ r x i) :
    mask r M x i = 0 := by rw [mask, of_apply, ite_eq_right h]

omit [Fintype m] [Fintype n] in
theorem crop_assemble (r : m → n → Prop) {M : Matrix m n ℝ} {a : ι → ℝ} {u : ι → m → ℝ}
    {v : ι → n → ℝ} (h : M = ∑ i, a i • vecMulVec (u i) (v i)) (x : m) (y : n) :
    crop r (assemble (fun i => (a i : ℂ)) u v) x y = ((mask r M x y : ℝ) : ℂ) := by
  by_cases g : r x y
  · simp only [crop, mask, of_apply, ite_eq_left g, assemble]
    rw [h, Matrix.sum_apply]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; push_cast; rfl
  · simp only [crop, mask, of_apply, ite_eq_right g, Complex.ofReal_zero]

/-- The trace pairing with a truncation in terms of two decompositions. -/
theorem trace_mask (r : m → n → Prop) {M D : Matrix m n ℝ} {a : ι → ℝ} {u : ι → m → ℝ}
    {v : ι → n → ℝ} {b : κ → ℝ} {x : κ → m → ℝ} {y : κ → n → ℝ}
    (hM : M = ∑ i, a i • vecMulVec (u i) (v i)) (hD : D = ∑ j, b j • vecMulVec (x j) (y j)) :
    ((trace (Dᵀ * mask r M) : ℝ) : ℂ) =
      crossing r u v x y (fun i => (a i : ℂ)) fun j => (b j : ℂ) := by
  rw [hD, trace_decomposition, crossing]
  push_cast
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  simp only [pairing, crop_assemble r hM, dotProduct, mulVec]
  push_cast
  exact Finset.sum_congr rfl fun s _ => congrArg _ (Finset.sum_congr rfl fun t _ => mul_comm _ _)

/-- The bound between the exponents two and four. -/
theorem triangular_low (hp : 2 ≤ p) (hp' : p ≤ 4) : Triangular p √2 := by
  refine ⟨Real.sqrt_nonneg _, fun {m n} _ _ _ r hr M => ?_⟩
  have h := Real.HolderConjugate.conjExponent (show 1 < p by linarith)
  refine norm_le_of_dual h (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _ _)) fun D => ?_
  obtain ⟨u, v, hu, hv, hM, -⟩ := exists_svd M
  obtain ⟨x, y, hx, hy, hD, -⟩ := exists_svd D
  have g := crossing_interpolate hp hp' h hr hu hv hx hy (singular_nonneg M) (singular_nonneg D)
  rw [← trace_mask r hM hD, Complex.norm_real] at g
  exact (Real.le_norm_self _).trans g

omit [Fintype n] in
/-- The square of a truncation is a sum of two truncated products. -/
theorem mask_mul_self {r : m → n → Prop} (hr : Nested r) (M : Matrix m n ℝ) :
    (mask r M)ᵀ * mask r M = mask (fun i j => ∀ x, r x i → r x j) ((mask r M)ᵀ * M) +
      mask (fun i j => ¬ ∀ x, r x i → r x j) (Mᵀ * mask r M) := by
  ext i j
  by_cases h : ∀ x, r x i → r x j
  · have e := crop_mul_left M h
    rw [crop_real, conjTranspose_eq_transpose_of_trivial] at e
    rw [Matrix.add_apply, e, mask_of_pos _ h, mask_of_neg _ (not_not_intro h), add_zero]
  · have e := crop_mul_right M ((hr.total i j).resolve_left h)
    rw [crop_real, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial] at e
    rw [Matrix.add_apply, e, mask_of_neg _ h, mask_of_pos _ h, zero_add]

omit [Fintype m] [Fintype n] in
theorem Nested.column {r : m → n → Prop} (hr : Nested r) :
    Nested fun i j => ∀ x, r x i → r x j := fun i i' j j' h h' => by
  rcases hr.total i i' with g | g
  · exact Or.inl fun x hx => h' x (g x hx)
  · exact Or.inr fun x hx => h x (g x hx)

omit [Fintype m] [Fintype n] in
theorem Nested.compl {r : m → n → Prop} (hr : Nested r) : Nested fun i j => ¬ r i j :=
  fun x y i j hx hy => by
    by_contra! h
    exact (hr x y j i h.1 h.2).elim hx hy

/-- From an exponent to its double. -/
theorem Triangular.double (hp : 1 < p) (h : Triangular p K) : Triangular (2*p) (2*K) := by
  refine ⟨mul_nonneg zero_le_two h.1, fun {m n} _ _ _ r hr M => ?_⟩
  classical
  set N := mask r M with hN
  have h0 := norm_nonneg (2*p) N
  have h1 := norm_nonneg (2*p) M
  have hh : 1/p = 1/(2*p) + 1/(2*p) := by field_simp; norm_num
  have h2 : norm p (Nᵀ * M) ≤ norm (2*p) N * norm (2*p) M := by
    have g := norm_mul_le (by linarith) (by linarith) hh Nᵀ M
    rwa [norm_transpose (by linarith)] at g
  have h3 : norm p (Mᵀ * N) ≤ norm (2*p) N * norm (2*p) M := by
    have g := norm_mul_le (by linarith) (by linarith) hh Mᵀ N
    rwa [norm_transpose (by linarith), mul_comm] at g
  have h4 : norm (2*p) N ^ 2 ≤ 2 * K * norm (2*p) M * norm (2*p) N := by
    rw [← norm_transpose_mul_self hp.le, hN, mask_mul_self hr M]
    refine (norm_add_le hp _ _).trans ((add_le_add (h.2 hr.column _)
      (h.2 hr.column.compl _)).trans ?_)
    rw [← hN]
    nlinarith [mul_le_mul_of_nonneg_left h2 h.1, mul_le_mul_of_nonneg_left h3 h.1]
  rcases h0.eq_or_lt with g | g
  · rw [← g]; exact mul_nonneg (mul_nonneg zero_le_two h.1) h1
  · exact le_of_mul_le_mul_right (by rwa [← sq]) g

theorem trace_mask_comm (r : m → n → Prop) (D M : Matrix m n ℝ) :
    trace (Dᵀ * mask r M) = trace ((mask r D)ᵀ * M) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, mask, of_apply, mul_ite,
    ite_mul, mul_zero, zero_mul]

/-- From an exponent to the conjugate one. -/
theorem Triangular.dual (h : p.HolderConjugate q) (hq : Triangular q K) : Triangular p K := by
  refine ⟨hq.1, fun {m n} _ _ _ r hr M => ?_⟩
  refine norm_le_of_dual h (mul_nonneg hq.1 (norm_nonneg _ _)) fun D => ?_
  rw [trace_mask_comm]
  refine (le_abs_self _).trans ((abs_trace_le h.symm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_right (hq.2 hr D) (norm_nonneg _ _)).trans_eq ?_
  ring

/-- Nested truncations are bounded for every exponent from two on. -/
theorem exists_triangular_of_two_le (hp : 2 ≤ p) : ∃ K, Triangular p K := by
  have h (k : ℕ) : ∀ p : ℝ, 2 ≤ p → p ≤ 2 ^ (k+2) → ∃ K, Triangular p K := by
    induction k with
    | zero => exact fun p hp hp' => ⟨_, triangular_low hp (by norm_num at hp'; exact hp')⟩
    | succ k hk =>
      intro p hp hp'
      rcases le_total p 4 with g | g
      · exact ⟨_, triangular_low hp g⟩
      · obtain ⟨K, hK⟩ := hk (p/2) (by linarith) (by rw [pow_succ] at hp'; linarith)
        have h1 := hK.double (by linarith)
        rw [mul_div_cancel₀ p two_ne_zero] at h1
        exact ⟨_, h1⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt p one_lt_two
  exact h k p hp (hk.le.trans (pow_le_pow_right₀ one_le_two (by omega)))

/-- Nested truncations are bounded for every exponent above one. -/
theorem exists_triangular (hp : 1 < p) : ∃ K, Triangular p K := by
  rcases le_total 2 p with h | h
  · exact exists_triangular_of_two_le h
  · have g := Real.HolderConjugate.conjExponent hp
    have h1 : 2 ≤ p.conjExponent := by
      rw [Real.conjExponent, le_div_iff₀ (by linarith)]; linarith
    obtain ⟨K, hK⟩ := exists_triangular_of_two_le h1
    exact ⟨K, hK.dual g⟩

theorem triangular_two : Triangular 2 1 :=
  ⟨zero_le_one, fun _ M => (norm_two_mask_le _ M).trans_eq (one_mul _).symm⟩

theorem triangular_eight : Triangular 8 (2 * √2) := by
  have h := (triangular_low (p := 4) (by norm_num) le_rfl).double (by norm_num)
  norm_num at h
  exact h

/-- The eighth order bound. -/
theorem norm_eight_mask_le [DecidableEq n] {r : m → n → Prop} (hr : Nested r)
    (M : Matrix m n ℝ) : norm 8 (mask r M) ≤ 2 * √2 * norm 8 M := triangular_eight.2 hr M

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
