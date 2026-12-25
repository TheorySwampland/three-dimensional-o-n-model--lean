module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Column
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Quantile

/-! The energy after the choice of the directions, divided into the removed rows, the
layers of rectangles and the uncovered parts, slow/far.md (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel)

variable {R C Λ : Type} [Fintype R] [Fintype C] [Fintype Λ] [DecidableEq R] [DecidableEq C]


open scoped Classical in
/-- The coefficients of the martingale of one layer `s`. The indices are a direction, an interval
of its quantiles, a segment of times and a row. -/
def coef (N : ℕ → Matrix R C ℝ) (A : ℕ → Matrix R R ℝ) (e : C → ℕ) (lab : ℕ → Λ) (lam β : ℝ)
    (K D n s j : ℕ) (p : ((Fin (K+1) × C) × Fin n) × Λ × R) : ℝ :=
  if p.1.1.1.val ≤ j ∧ label (lost (cum N) lam K p.1.1) e D j/2^s = p.1.2.val ∧
      p.1.2.val % 2 = 0 ∧ lab j = p.2.1 then
    (gate A β j *ᵥ (N j *ᵥ piece (lost (cum N) lam K p.1.1) e D s p.1.2)) p.2.2 else 0

variable {N N' : ℕ → Matrix R C ℝ} {A A' : ℕ → Matrix R R ℝ} {e : C → ℕ} {lab lab' : ℕ → Λ}
  {lam β : ℝ} {K D n s j : ℕ}

omit [Fintype Λ] in
/-- The coefficients at the step `j` are known at this step. -/
theorem coef_congr (hN : ∀ i ≤ j, N i = N' i) (hA : ∀ i ≤ j, A i = A' i) (hl : lab j = lab' j) :
    coef N A e lab lam β K D n s j = coef N' A' e lab' lam β K D n s j := by
  ext p
  rw [coef, coef]
  by_cases h : p.1.1.1.val ≤ j
  · have h1 : lost (cum N) lam K p.1.1 = lost (cum N') lam K p.1.1 := by
      refine pick_congr (fun i hi => ?_) _
      unfold cum gram
      exact sum_congr rfl fun l hl => by
        rw [hN l (by have := mem_range.mp hl; omega)]
    rw [h1, hl, gate_congr hA, hN j le_rfl]
  · rw [ite_eq_right fun h' => h h'.1, ite_eq_right fun h' => h h'.1]

/-- The energy of one layer. -/
def layer (N : ℕ → Matrix R C ℝ) (A : ℕ → Matrix R R ℝ) (e : C → ℕ) (lam β : ℝ)
    (K D s j : ℕ) (γ : Fin (K+1) × C) : ℝ :=
  if γ.1.val ≤ j ∧ label (lost (cum N) lam K γ) e D j/2^s % 2 = 0 then
    ∑ ρ, (gate A β j *ᵥ (N j *ᵥ piece (lost (cum N) lam K γ) e D s
      (label (lost (cum N) lam K γ) e D j/2^s))) ρ ^ 2 else 0

theorem coef_energy (hn : ∀ γ t, label (lost (cum N) lam K γ) e D t < n) :
    ∑ p, coef N A e lab lam β K D n s j p ^ 2 = ∑ γ, layer N A e lam β K D s j γ := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => ?_
  let i₀ : Fin n := ⟨label (lost (cum N) lam K γ) e D j/2^s,
    (Nat.div_le_self _ _).trans_lt (hn γ j)⟩
  rw [sum_eq_single i₀, Fintype.sum_prod_type, sum_eq_single (lab j)]
  · rw [layer]
    by_cases h : γ.1.val ≤ j ∧ label (lost (cum N) lam K γ) e D j/2^s % 2 = 0
    · rw [ite_eq_left h]
      exact sum_congr rfl fun ρ _ => by rw [coef, ite_eq_left ⟨h.1,rfl,h.2,rfl⟩]
    · rw [ite_eq_right h]
      exact sum_eq_zero fun ρ _ => by
        rw [coef, ite_eq_right fun h' => h ⟨h'.1,h'.2.2.1⟩, zero_pow two_ne_zero]
  · intro μ _ hμ
    exact sum_eq_zero fun ρ _ => by
      rw [coef, ite_eq_right fun h' => hμ h'.2.2.2.symm, zero_pow two_ne_zero]
  · simp
  · intro i _ hi
    exact sum_eq_zero fun q _ => by
      rw [coef, ite_eq_right fun h' => hi (Fin.ext h'.2.1.symm), zero_pow two_ne_zero]
  · simp

omit [DecidableEq C] in
theorem piece_zero (i : ℕ) : piece (0 : C → ℝ) e D s i = 0 := by
  ext c; simp [piece]

omit [DecidableEq C] in
theorem rest_zero (i : ℕ) : rest (0 : C → ℝ) e D i = 0 := by
  ext c; simp [rest]

/-- The energy after the choice, by the layers. -/
theorem after_le (hA : ∀ j, (A j)ᵀ = A j) (hβ : 0 < β) (hlam : 0 < lam)
    (hdead : ∀ j ρ c, e c ≤ j → N j ρ c = 0) :
    after N lam K ≤ √(#(losses A β K) : ℝ) * √(total (∑ j ∈ range K, N j * (N j)ᵀ)) +
      (D+2) * (∑ s ∈ range (D+1), ∑ j ∈ range K, ∑ γ, layer N A e lam β K D s j γ +
        #(losses (cum N) lam K) * (√(total (gram N K)) * √((2^D)⁻¹))) := by
  classical
  have hS : ∀ j, (cum N j)ᵀ = cum N j := fun j => gram_transpose _
  have hv : Bessel (lost (cum N) lam K) := lost_bessel hS hlam
  let v := lost (cum N) lam K
  have hv1 (γ) : ∑ c, v γ c ^ 2 ≤ 1 := by rw [← dot_self]; exact hv.self_le γ
  let y : ℕ → Fin (K+1) × C → C → ℝ := fun j γ => rest (v γ) e D (label (v γ) e D j)
  -- the removed rows
  have h1 : ∑ j ∈ range K, ∑ γ, ∑ ρ, (peel A β (j+1) *ᵥ (N j *ᵥ v γ)) ρ ^ 2 ≤
      √(#(losses A β K) : ℝ) * √(total (∑ j ∈ range K, N j * (N j)ᵀ)) := by
    refine le_trans ?_ (lost_energy hA hβ (K := K) (∑ j ∈ range K, N j * (N j)ᵀ))
    simp only [sum_mulVec, dotProduct_sum]
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun j hj => ?_
    have hw : Bessel (lost A β K) := lost_bessel hA hβ
    have h2 (z : R → ℝ) : ∑ ρ, (peel A β (j+1) *ᵥ z) ρ ^ 2 ≤ ∑ μ, (lost A β K μ ⬝ᵥ z)^2 := by
      rw [peel_mulVec (K := K) (mem_range.mp hj).le]
      refine (synthesis hw _).trans (sum_le_sum fun μ _ => ?_)
      split_ifs
      · rfl
      · simpa using sq_nonneg _
    refine (sum_le_sum fun γ _ => h2 _).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun μ _ => ?_
    have h3 : lost A β K μ ⬝ᵥ (N j * (N j)ᵀ) *ᵥ lost A β K μ =
        ((N j)ᵀ *ᵥ lost A β K μ) ⬝ᵥ ((N j)ᵀ *ᵥ lost A β K μ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [h3]
    refine le_trans (le_of_eq (sum_congr rfl fun γ _ => ?_)) (hv _)
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  -- one kept direction at one time
  have h2 (j : ℕ) (γ : Fin (K+1) × C) (h : γ.1.val ≤ j) :
      ∑ ρ, (gate A β j *ᵥ (N j *ᵥ v γ)) ρ ^ 2 ≤ (D+2) * (∑ s ∈ range (D+1),
        layer N A e lam β K D s j γ + ∑ ρ, (N j *ᵥ y j γ) ρ ^ 2) := by
    let z : ℕ → R → ℝ := fun s => if s < D+1 then (if label (v γ) e D j/2^s % 2 = 0 then
      gate A β j *ᵥ (N j *ᵥ piece (v γ) e D s (label (v γ) e D j/2^s)) else 0) else
        gate A β j *ᵥ (N j *ᵥ y j γ)
    have h3 : gate A β j *ᵥ (N j *ᵥ v γ) = ∑ s ∈ range (D+2), z s := by
      have h0 : ∑ s ∈ range (D+2), z s = ∑ s ∈ range (D+1), z s + z (D+1) := sum_range_succ _ _
      rw [h0, mulVec_split (hv1 γ) (hdead j), mulVec_add, mulVec_sum]
      congr 1
      · refine sum_congr rfl fun s hs => ?_
        simp only [z, ite_eq_left (mem_range.mp hs)]
        split_ifs <;> simp
      · simp [z, y]
    rw [h3]
    have h4 := sq_sum_le_card (range (D+2)) z
    simp only [Finset.sum_apply]
    refine h4.trans ?_
    rw [card_range, sum_range_succ]
    push_cast
    refine mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum fun s hs => ?_) ?_) (by positivity)
    · simp only [z, ite_eq_left (mem_range.mp hs), layer]
      by_cases h5 : label (v γ) e D j/2^s % 2 = 0
      · rw [ite_eq_left h5, ite_eq_left ⟨h,h5⟩]
      · rw [ite_eq_right h5, ite_eq_right fun h' => h5 h'.2]; simp
    · simp only [z, lt_irrefl, ite_false]
      exact gate_le hA hβ j _
  have h3 (γ : Fin (K+1) × C) : ∑ j ∈ range K, ∑ ρ, (N j *ᵥ y j γ) ρ ^ 2 ≤
      if γ ∈ losses (cum N) lam K then √(total (gram N K)) * √((2^D)⁻¹) else 0 := by
    split_ifs with hγ
    · let G : Matrix (Fin K × R) C ℝ := Matrix.of fun q c => N q.1 q.2 c
      have h4 := rest_energy (e := e) (D := D) (hv1 γ) G (n := 2^(D+1))
        (fun q => label (v γ) e D q.1) fun q => label_lt (hv1 γ) _
      have h5 : Gᵀ * G = gram N K := by
        ext a b
        rw [gram, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          ← Fin.sum_univ_eq_sum_range (fun j => ((N j)ᵀ * N j) a b)]
        exact sum_congr rfl fun j _ => by rw [Matrix.mul_apply]; rfl
      rw [h5, Fintype.sum_prod_type] at h4
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ ρ, (N j *ᵥ y j γ) ρ ^ 2)]
      exact h4
    · have h4 : v γ = 0 := by simpa [losses] using hγ
      refine (sum_eq_zero fun j _ => sum_eq_zero fun ρ _ => ?_).le
      simp [y, h4, rest_zero]
  have h4 : after N lam K ≤ ∑ j ∈ range K, ∑ γ, ∑ ρ, (peel A β (j+1) *ᵥ (N j *ᵥ v γ)) ρ ^ 2 +
      ∑ j ∈ range K, ∑ γ, (D+2) * (∑ s ∈ range (D+1), layer N A e lam β K D s j γ +
        ∑ ρ, (N j *ᵥ y j γ) ρ ^ 2) := by
    rw [after, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun γ _ => ?_
    have h5 : 0 ≤ ∑ s ∈ range (D+1), layer N A e lam β K D s j γ := sum_nonneg fun s _ => by
      rw [layer]; split_ifs
      · exact sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    have h6 : 0 ≤ ∑ ρ, (N j *ᵥ y j γ) ρ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h7 : 0 ≤ ∑ ρ, (peel A β (j+1) *ᵥ (N j *ᵥ v γ)) ρ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    split_ifs with h
    · rw [← gate_dot hA hβ j]
      linarith [h2 j γ h]
    · positivity
  refine h4.trans (add_le_add h1 ?_)
  simp only [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) ?_) (by positivity)
  · simp only [sum_comm (s := (univ : Finset (Fin (K+1) × C)))]
    rw [sum_comm]
  · rw [sum_comm]
    refine (sum_le_sum fun γ _ => h3 γ).trans (le_of_eq ?_)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
