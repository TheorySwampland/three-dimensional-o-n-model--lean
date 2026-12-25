module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Gate

/-! The choice of the column directions, slow/far.md (7) and (8). The rows before the
choice of a direction cost a logarithm in the operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]


/-- The sum of the squares of the first `k` steps. -/
def gram (N : ℕ → Matrix R C ℝ) (k : ℕ) : Matrix C C ℝ := ∑ j ∈ range k, (N j)ᵀ * N j

/-- The squares including the current step. -/
def cum (N : ℕ → Matrix R C ℝ) (k : ℕ) : Matrix C C ℝ := gram N (k+1)

variable {N : ℕ → Matrix R C ℝ}

omit [Fintype C] [DecidableEq C] in
theorem gram_transpose (k : ℕ) : (gram N k)ᵀ = gram N k := by
  rw [gram, transpose_sum]
  exact sum_congr rfl fun j _ => by rw [transpose_mul, transpose_transpose]

omit [DecidableEq C] in
theorem gram_form (k : ℕ) (x : C → ℝ) :
    x ⬝ᵥ gram N k *ᵥ x = ∑ j ∈ range k, ∑ ρ, (N j *ᵥ x) ρ ^ 2 := by
  rw [gram, sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_self]

variable {lam : ℝ} (hlam : 0 < lam) {K : ℕ}

include hlam

theorem cum_pick {t : ℕ} {x : C → ℝ} (h : peel (cum N) lam t *ᵥ x = 0) :
    ∑ j ∈ range t, ∑ ρ, (N j *ᵥ x) ρ ^ 2 ≤ lam * ∑ c, x c ^ 2 := by
  cases t with
  | zero => simpa using mul_nonneg hlam.le (sum_nonneg fun c _ => sq_nonneg (x c))
  | succ t =>
    rw [← gram_form, ← dot_self x]
    exact form_peel (S := cum N) (k := t) (fun j => gram_transpose _) hlam h

variable (hN : ∀ j, K ≤ j → N j = 0)

include hN

/-- The number of the chosen directions. -/
theorem card_columns : lam^2 * #(losses (cum N) lam K) ≤ total (gram N K) := by
  classical
  have hS : ∀ j, (cum N j)ᵀ = cum N j := fun j => gram_transpose _
  have h1 := lost_energy hS hlam (K := K) (gram N K)
  have h2 : lam * #(losses (cum N) lam K) ≤
      ∑ γ, lost (cum N) lam K γ ⬝ᵥ gram N K *ᵥ lost (cum N) lam K γ := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun γ hγ => ?_).trans (sum_le_univ_sum_of_nonneg fun γ => ?_)
    · obtain h3 | h3 := pick_self hS hlam γ.1 γ.2
      · exact absurd h3 (mem_filter.mp hγ).2
      · refine h3.2.trans ?_
        rw [cum, gram_form, gram_form]
        have h4 (j : ℕ) (hj : K ≤ j) : ∑ ρ, (N j *ᵥ pick (cum N) lam γ.1 γ.2) ρ ^ 2 = 0 := by
          simp [hN j hj]
        have h5 : ∑ j ∈ range (K+1), ∑ ρ, (N j *ᵥ pick (cum N) lam γ.1 γ.2) ρ ^ 2 =
            ∑ j ∈ range K, ∑ ρ, (N j *ᵥ pick (cum N) lam γ.1 γ.2) ρ ^ 2 := by
          rw [sum_range_succ, h4 K le_rfl, add_zero]
        refine le_trans ?_ h5.le
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr γ.1.isLt)
          fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    · rw [gram_form]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set n : ℝ := (#(losses (cum N) lam K) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h3 := h2.trans h1
  have h4 : (√n * √(total (gram N K)))^2 = n * total (gram N K) := by
    rw [mul_pow, Real.sq_sqrt hn, Real.sq_sqrt (total_nonneg _)]
  have h5 : (lam * n)^2 ≤ n * total (gram N K) := by
    rw [← h4]; exact pow_le_pow_left₀ (by positivity) h3 2
  obtain h0 | h0 := hn.eq_or_lt
  · rw [← h0, mul_zero]; exact total_nonneg _
  · nlinarith

/-- The energy after the choice of the directions. -/
def after (N : ℕ → Matrix R C ℝ) (lam : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, ∑ γ : Fin (K+1) × C, if γ.1.val ≤ j then
    ∑ ρ, (N j *ᵥ lost (cum N) lam K γ) ρ ^ 2 else 0

theorem column_bound {I : Type} [Fintype I] {u : I → C → ℝ} (hu : Bessel u) {L : ℕ}
    (hL : #(losses (cum N) lam K) < 2^L) :
    ∑ i, u i ⬝ᵥ gram N K *ᵥ u i ≤
      3 * (lam * Fintype.card I + L^2 * lam * Fintype.card I + after N lam K) := by
  classical
  have hS : ∀ j, (cum N j)ᵀ = cum N j := fun j => gram_transpose _
  have hv : Bessel (lost (cum N) lam K) := lost_bessel hS hlam
  let c : I → Fin (K+1) × C → ℝ := fun i γ => lost (cum N) lam K γ ⬝ᵥ u i
  let G : Matrix (Fin K × R) (Fin (K+1) × C) ℝ :=
    Matrix.of fun q γ => (N q.1 *ᵥ lost (cum N) lam K γ) q.2
  have hui (i : I) : ∑ a, u i a ^ 2 ≤ 1 := by rw [← dot_self]; exact hu.self_le i
  have hc (i : I) : ∑ γ, c i γ ^ 2 ≤ 1 := (hv (u i)).trans (hu.self_le i)
  -- the parts of one vector
  have e0 (i : I) (q : Fin K × R) : (N q.1 *ᵥ u i) q.2 = (N q.1 *ᵥ (gate (cum N) lam K *ᵥ u i)) q.2 +
      ((Matrix.of fun q γ => if q.1.val < γ.1.val then G q γ else 0) *ᵥ c i) q +
      ∑ γ, (if γ.1.val ≤ q.1.val then G q γ else 0) * c i γ := by
    have h1 : u i = gate (cum N) lam K *ᵥ u i + ∑ γ, c i γ • lost (cum N) lam K γ := by
      have h2 := peel_mulVec (A := cum N) (β := lam) (le_refl K) (u i)
      simp only [ite_eq_left (Nat.le_of_lt_succ (Fin.isLt _))] at h2
      rw [← h2, gate, sub_mulVec, one_mulVec, sub_add_cancel]
    conv_lhs => rw [h1, mulVec_add, mulVec_sum]
    rw [Pi.add_apply, Finset.sum_apply, add_assoc]
    congr 1
    rw [mulVec, dotProduct, ← sum_add_distrib]
    refine sum_congr rfl fun γ _ => ?_
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, of_apply]
    change c i γ * G q γ = _
    split_ifs <;> first | omega | ring
  have e1 : ∑ i, ∑ q : Fin K × R, (N q.1 *ᵥ (gate (cum N) lam K *ᵥ u i)) q.2 ^ 2 ≤
      lam * Fintype.card I := by
    have h1 (i : I) : ∑ q : Fin K × R, (N q.1 *ᵥ (gate (cum N) lam K *ᵥ u i)) q.2 ^ 2 ≤ lam := by
      have h2 : peel (cum N) lam (K+1) *ᵥ (gate (cum N) lam K *ᵥ u i) = 0 := by
        rw [gate, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, (peel_proj hS hlam _).2, sub_self,
          zero_mulVec]
      have h3 := cum_pick hlam h2
      rw [sum_range_succ, hN K le_rfl] at h3
      rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
        (fun j => ∑ ρ, (N j *ᵥ (gate (cum N) lam K *ᵥ u i)) ρ ^ 2)]
      have h4 := (gate_le hS hlam K (u i)).trans (hui i)
      have h5 := mul_le_mul_of_nonneg_left h4 hlam.le
      simp only [zero_mulVec, Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero, add_zero] at h3
      linarith
    refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have e2 : ∑ i, ∑ q, ((Matrix.of fun q γ => if q.1.val < γ.1.val then G q γ else 0) *ᵥ c i) q ^ 2 ≤
      L^2 * lam * Fintype.card I := by
    have hB : Block G (fun q => q.1.val) (fun γ => γ.1.val) lam := fun t e he => by
      have h2 : ∑ q : Fin K × R with q.1.val < t, (G *ᵥ e) q ^ 2 ≤
          ∑ j ∈ range t, ∑ ρ, (N j *ᵥ ∑ γ, e γ • lost (cum N) lam K γ) ρ ^ 2 := by
        have h3 (q : Fin K × R) : (G *ᵥ e) q = (N q.1 *ᵥ ∑ γ, e γ • lost (cum N) lam K γ) q.2 := by
          rw [mulVec_sum, Finset.sum_apply]
          exact sum_congr rfl fun γ _ => by
            rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
        rw [sum_filter, Fintype.sum_prod_type]
        simp only [h3]
        rw [Fin.sum_univ_eq_sum_range (fun j => ∑ ρ, if j < t then
          (N j *ᵥ ∑ γ, e γ • lost (cum N) lam K γ) ρ ^ 2 else 0)]
        calc _ = ∑ j ∈ range K with j < t, ∑ ρ, (N j *ᵥ ∑ γ, e γ • lost (cum N) lam K γ) ρ ^ 2 := by
              rw [sum_filter]
              exact sum_congr rfl fun j _ => by split_ifs <;> simp
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg
            (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
            fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
      refine h2.trans ((cum_pick hlam ?_).trans
        (mul_le_mul_of_nonneg_left (synthesis hv e) hlam.le))
      rw [mulVec_sum]
      refine sum_eq_zero fun γ _ => ?_
      by_cases h3 : γ.1.val < t
      · rw [he γ h3, zero_smul, mulVec_zero]
      · rw [mulVec_smul, lost, peel_pick_zero hS hlam (not_lt.mp h3), smul_zero]
    have h1 := hB.order hlam.le (A₀ := losses (cum N) lam K) (fun q γ hγ => by
      have h3 : lost (cum N) lam K γ = 0 := by simpa [losses] using hγ
      simp [G, h3]) hL
    refine (sum_le_sum fun i _ => (h1 (c i)).trans
      (mul_le_of_le_one_right (by positivity) (hc i))).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have e3 : ∑ i, ∑ q, (∑ γ, (if γ.1.val ≤ q.1.val then G q γ else 0) * c i γ)^2 ≤
      after N lam K := by
    rw [sum_comm]
    have h1 (q : Fin K × R) : ∑ i, (∑ γ, (if γ.1.val ≤ q.1.val then G q γ else 0) * c i γ)^2 ≤
        ∑ γ, (if γ.1.val ≤ q.1.val then G q γ else 0)^2 := by
      set a : Fin (K+1) × C → ℝ := fun γ => if γ.1.val ≤ q.1.val then G q γ else 0
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        ((hu (∑ γ, a γ • lost (cum N) lam K γ)).trans ?_)
      · congr 1
        rw [dotProduct_sum]
        exact sum_congr rfl fun γ _ => by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      · rw [dot_self]; exact synthesis hv a
    refine (sum_le_sum fun q _ => h1 q).trans (le_of_eq ?_)
    rw [after, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun j =>
      ∑ γ : Fin (K+1) × C, if γ.1.val ≤ j then
        ∑ ρ, (N j *ᵥ lost (cum N) lam K γ) ρ ^ 2 else 0) K]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun γ _ => ?_
    split_ifs
    · rfl
    · simp
  have e4 (i : I) : u i ⬝ᵥ gram N K *ᵥ u i = ∑ q : Fin K × R, (N q.1 *ᵥ u i) q.2 ^ 2 := by
    rw [gram_form, Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
      (fun j => ∑ ρ, (N j *ᵥ u i) ρ ^ 2)]
  simp only [e4]
  have e5 : ∑ i, ∑ q : Fin K × R, (N q.1 *ᵥ u i) q.2 ^ 2 ≤
      ∑ i, ∑ q : Fin K × R, 3 * ((N q.1 *ᵥ (gate (cum N) lam K *ᵥ u i)) q.2 ^ 2 +
        ((Matrix.of fun q γ => if q.1.val < γ.1.val then G q γ else 0) *ᵥ c i) q ^ 2 +
        (∑ γ, (if γ.1.val ≤ q.1.val then G q γ else 0) * c i γ)^2) :=
    sum_le_sum fun i _ => sum_le_sum fun q _ => by
      rw [e0 i q]
      set x := (N q.1 *ᵥ (gate (cum N) lam K *ᵥ u i)) q.2
      set y := ((Matrix.of fun q γ => if q.1.val < γ.1.val then G q γ else 0) *ᵥ c i) q
      set z := ∑ γ, (if γ.1.val ≤ q.1.val then G q γ else 0) * c i γ
      nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
  refine e5.trans ?_
  simp only [← mul_sum, sum_add_distrib]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
