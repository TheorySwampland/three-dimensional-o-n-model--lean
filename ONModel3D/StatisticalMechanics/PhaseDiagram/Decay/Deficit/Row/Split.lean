module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Vector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Basic

/-! A matrix with a finite Schatten norm is a sum of a part with a small operator
norm and a part with a bounded square sum. This replaces Hölder's inequality and the
truncation in the Schatten norms of slow/far.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel singular singular_nonneg norm_nonneg norm_rpow exists_svd)

variable {ι I A J : Type} [Fintype ι] [Fintype I] [Fintype A] [Fintype J]


section Sum

variable {u : ι → I → ℝ} {v : ι → A → ℝ} (hu : Bessel u) (hv : Bessel v)

omit [Fintype I] [Fintype A] in
theorem sum_eq_mul [DecidableEq ι] (u : ι → I → ℝ) (v : ι → A → ℝ) (c : ι → ℝ) :
    ∑ i, c i • vecMulVec (u i) (v i) = (Matrix.of u)ᵀ * diagonal c * Matrix.of v := by
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply, of_apply, of_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul]
  ring

include hu hv

theorem op_sum {c : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, c i ^ 2 ≤ B) :
    Op (∑ i, c i • vecMulVec (u i) (v i)) B := by
  classical
  have h1 : Op (diagonal c) B := fun z => by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal, mul_pow]
    exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
  rw [sum_eq_mul]
  have h2 := (((op_of_bessel hu).transpose zero_le_one).mul zero_le_one h1).mul
    (by linarith) (op_of_bessel hv)
  simpa using h2

theorem total_sum (c : ι → ℝ) : total (∑ i, c i • vecMulVec (u i) (v i)) ≤ ∑ i, c i ^ 2 := by
  classical
  have h1 : total (diagonal c) = ∑ i, c i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · rw [diagonal_apply_eq]
    · intro j _ hj; rw [diagonal_apply_ne _ hj.symm, zero_pow two_ne_zero]
    · simp
  rw [sum_eq_mul]
  refine (total_mul_right ((op_of_bessel hv).transpose zero_le_one) _).trans ?_
  rw [one_mul, ← h1]
  simpa using total_mul_left ((op_of_bessel hu).transpose zero_le_one) (diagonal c)

end Sum

variable [DecidableEq A]

theorem singular_le {U : Matrix I A ℝ} {q : ℕ} (hq : q ≠ 0) {u : ℝ}
    (h : Schatten.norm q U ≤ u) : ∑ i, singular U i ^ q ≤ u ^ q ∧ ∀ i, singular U i ≤ u := by
  have h1 : ∑ i, singular U i ^ q ≤ u ^ q := by
    have h2 := norm_rpow (p := q) (by exact_mod_cast Nat.pos_of_ne_zero hq) U
    simp only [Real.rpow_natCast] at h2
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _ _) h q
  refine ⟨h1, fun i => le_of_pow_le_pow_left₀ hq ((norm_nonneg _ _).trans h) ?_⟩
  exact (single_le_sum (f := fun i => singular U i ^ q)
    (fun j _ => pow_nonneg (singular_nonneg U j) q) (mem_univ i)).trans h1

/-- The division at the height `θ`. -/
theorem cut {U : Matrix I A ℝ} {q : ℕ} (hq : 2 ≤ q) {u θ : ℝ} (hθ : 0 < θ)
    (h : Schatten.norm q U ≤ u) : ∃ U₁ U₂ : Matrix I A ℝ, U = U₁ + U₂ ∧ Op U₁ (θ^2) ∧
      Op U₂ (u^2) ∧ total U₂ ≤ u^q / θ^(q-2) := by
  classical
  obtain ⟨x,y,hx,hy,hU,-⟩ := exists_svd U
  obtain ⟨h1,h2⟩ := singular_le (by omega) h
  let c : A → ℝ := fun i => if singular U i ≤ θ then singular U i else 0
  let d : A → ℝ := fun i => if singular U i ≤ θ then 0 else singular U i
  refine ⟨∑ i, c i • vecMulVec (x i) (y i), ∑ i, d i • vecMulVec (x i) (y i), ?_,
    op_sum hx hy (sq_nonneg _) fun i => ?_, op_sum hx hy (sq_nonneg _) fun i => ?_,
    (total_sum hx hy d).trans ?_⟩
  · rw [← sum_add_distrib]
    conv_lhs => rw [hU]
    refine sum_congr rfl fun i _ => ?_
    simp only [c, d]
    split_ifs <;> simp
  · simp only [c]
    split_ifs with h3
    · exact pow_le_pow_left₀ (singular_nonneg U i) h3 2
    · simpa using sq_nonneg θ
  · simp only [d]
    split_ifs with h3
    · simpa using sq_nonneg u
    · exact pow_le_pow_left₀ (singular_nonneg U i) (h2 i) 2
  · rw [le_div_iff₀ (pow_pos hθ _)]
    refine le_trans ?_ h1
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    simp only [d]
    split_ifs with h3
    · simpa using pow_nonneg (singular_nonneg U i) q
    · calc singular U i ^ 2 * θ^(q-2) ≤ singular U i ^ 2 * singular U i ^ (q-2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le (not_le.mp h3).le _) (sq_nonneg _)
        _ = singular U i ^ q := by rw [← pow_add]; congr 1; omega

omit [DecidableEq A] in
theorem total_add_le (X Y : Matrix I A ℝ) : total (X + Y) ≤ 2 * total X + 2 * total Y := by
  simp only [total, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (X i a - Y i a)]

/-- The square sum of a product, for a family of bounded overlap. -/
theorem total_mul_cut {V : Matrix I A ℝ} {q : ℕ} (hq : 2 ≤ q) {v θ b : ℝ} (hθ : 0 < θ)
    (h : Schatten.norm q V ≤ v) {X : Matrix A J ℝ} (hb : 0 ≤ b) (hX : Op Xᵀ b) :
    total (V * X) ≤ 2 * (θ^2 * total X) + 2 * (b * (v^q / θ^(q-2))) := by
  classical
  obtain ⟨V₁,V₂,hV,h1,-,h3⟩ := cut hq hθ h
  rw [hV, Matrix.add_mul]
  have h4 := total_mul_left h1 X
  have h5 := (total_mul_right hX V₂).trans (mul_le_mul_of_nonneg_left h3 hb)
  linarith [total_add_le (V₁ * X) (V₂ * X)]

/-- The forms of a family of bounded overlap. -/
theorem form_sum_le {L : Matrix A A ℝ} {l θ b r : ℝ} (hθ : 0 < θ) (hl : Schatten.norm 4 L ≤ l)
    {X : Matrix A J ℝ} (hb : 0 ≤ b) (hX : Op Xᵀ b) (hr : total X ≤ r) :
    ∑ j, X.col j ⬝ᵥ L *ᵥ X.col j ≤ θ * r + b * (l^4 / θ^3) := by
  classical
  obtain ⟨x,y,hx,hy,hL,-⟩ := exists_svd L
  have hl' : Schatten.norm ((4:ℕ):ℝ) L ≤ l := by exact_mod_cast hl
  obtain ⟨h1,-⟩ := singular_le (by norm_num) hl'
  have h2 (j : J) : X.col j ⬝ᵥ L *ᵥ X.col j =
      ∑ i, singular L i * ((x i ⬝ᵥ X.col j) * (y i ⬝ᵥ X.col j)) := by
    conv_lhs => rw [hL]
    rw [sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm (X.col j)]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have h3 (z : A → ℝ) (hz : z ⬝ᵥ z ≤ 1) : ∑ j, (z ⬝ᵥ X.col j)^2 ≤ b := by
    have h4 := hX z
    rw [← dot_self z] at h4
    refine le_trans (le_of_eq ?_) (h4.trans (mul_le_of_le_one_right hb hz))
    refine sum_congr rfl fun j _ => ?_
    rw [dotProduct_comm]; rfl
  have h4 (z : A → A → ℝ) (hz : Bessel z) : ∑ i, ∑ j, (z i ⬝ᵥ X.col j)^2 ≤ r := by
    rw [sum_comm]
    refine (sum_le_sum fun j _ => hz (X.col j)).trans (le_trans (le_of_eq ?_) hr)
    rw [← total_transpose]
    exact sum_congr rfl fun j _ => dot_self _
  have h5 (i : A) : singular L i ≤ θ + singular L i ^ 4 / θ^3 := by
    have h0 := singular_nonneg L i
    obtain h | h := le_total (singular L i) θ
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · have : singular L i ≤ singular L i ^ 4 / θ^3 := by
        rw [le_div_iff₀ (by positivity)]
        calc _ ≤ singular L i * singular L i ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le h 3) h0
          _ = _ := by ring
      linarith
  let t : A → ℝ := fun i => (∑ j, (x i ⬝ᵥ X.col j)^2 + ∑ j, (y i ⬝ᵥ X.col j)^2)/2
  have ht : ∀ i, t i ≤ b := fun i => by
    have := h3 _ (hx.self_le i)
    have := h3 _ (hy.self_le i)
    simp only [t]; linarith
  have ht0 : ∀ i, 0 ≤ t i := fun i => by positivity
  have htr : ∑ i, t i ≤ r := by
    rw [← sum_div, sum_add_distrib]
    linarith [h4 x hx, h4 y hy]
  simp only [h2]
  rw [sum_comm]
  calc _ ≤ ∑ i, singular L i * t i := sum_le_sum fun i _ => by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (singular_nonneg L i)
        simp only [t]
        rw [← sum_add_distrib, sum_div]
        refine sum_le_sum fun j _ => ?_
        nlinarith [sq_nonneg (x i ⬝ᵥ X.col j - y i ⬝ᵥ X.col j)]
    _ ≤ ∑ i, (θ * t i + b * (singular L i ^ 4 / θ^3)) := sum_le_sum fun i _ => by
        have h6 := mul_le_mul_of_nonneg_right (h5 i) (ht0 i)
        have h7 : singular L i ^ 4 / θ^3 * t i ≤ singular L i ^ 4 / θ^3 * b :=
          mul_le_mul_of_nonneg_left (ht i) (by positivity)
        linarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div (f := fun i => singular L i ^ 4)]
        exact add_le_add (mul_le_mul_of_nonneg_left htr hθ.le)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
