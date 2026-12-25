module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Third
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Moment
import Mathlib.Algebra.Order.Star.Real

/-! The moments of the martingale part of the frozen third cumulants in square norm, the
moments of a mean over the phases, and the square function of the second cumulants at the phases.
slow/triangle.md (4), positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}

/-- The coefficient of the noise of the frozen third cumulants, without the strength. -/
def coefThree (F : Flow V K) (s : V → ℕ) (k : Fin K) : Matrix V (V × V) ℝ := Matrix.of fun x p =>
  F.on s k x * (F.on s k p.1 * F.on s k p.2) * F.third k x p.1 p.2

/-- The rows of the square function of the third cumulants. -/
def rowsThree (F : Flow V K) (s : V → ℕ) : Matrix (Fin K × V) (V × V) ℝ :=
  Matrix.of fun p c => F.θ p.1 * coefThree F s p.1 p.2 c

/-- A matrix as one column. -/
def column {R C : Type} (M : Matrix R C ℝ) : Matrix (R × C) Unit ℝ := Matrix.of fun p _ => M p.1 p.2

omit [Fintype V] [DecidableEq V] in
theorem norm_column {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (M : Matrix R C ℝ) :
    norm 4 (column M) = norm 2 M := by
  refine (pow_left_inj₀ (norm_nonneg 4 _) (norm_nonneg 2 _) four_ne_zero).mp ?_
  rw [norm_four_pow, show 4 = 2*2 from rfl, pow_mul, norm_two_sq]
  simp only [univ_unique, sum_singleton, Matrix.mul_apply, transpose_apply, column, of_apply,
    Fintype.sum_prod_type, sq]

omit [Fintype V] [DecidableEq V] in
theorem norm_two_unit (A : Matrix Unit Unit ℝ) : norm 2 A = |A () ()| := by
  refine (sq_eq_sq₀ (norm_nonneg 2 _) (abs_nonneg _)).mp ?_
  rw [norm_two_sq, sq_abs]
  simp

/-- The rows of a family of coefficients. -/
def noiseRows {R C : Type} (θ : Fin K → ℝ) (B : Fin K → Matrix R C ℝ) : Matrix (Fin K × R) C ℝ :=
  Matrix.of fun p c => θ p.1 * B p.1 p.2 c

/-- The moments of a martingale in square norm. -/
theorem square_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C₀, 0 ≤ C₀ ∧
    ∀ {Ω R C : Type} [Fintype Ω] [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
      {T : Schatten.Tree Ω}, T.Regular κ →
      ∀ {K : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε → ∀ {θ : Ω → Fin K → ℝ} {c : Fin K → Ω → ℝ}
        {B : Ω → Fin K → Matrix R C ℝ}, (∀ k ω, θ ω k = ε k ω * c k ω) →
        (∀ k : Fin K, T.Known k.val fun ω => c k ω • B ω k) →
        T.moment (4*r) (fun ω => norm 2 (∑ k, θ ω k • B ω k)) ≤
          C₀ * T.moment (4*r) fun ω => norm 2 (noiseRows (θ ω) (B ω)) := by
  obtain ⟨C,hC,h⟩ := path_moment r hr hκ
  refine ⟨C*3, by positivity, fun {Ω R D} _ _ _ _ _ {T} hT {K ε} hε {θ c B} hθ hN => ?_⟩
  let N : ℕ → Ω → Matrix (R × D) Unit ℝ := fun k ω => if hk : k < K then
    column (c ⟨k,hk⟩ ω • B ω ⟨k,hk⟩) else 0
  have hN' (k : Fin K) (ω : Ω) : N k ω = column (c k ω • B ω k) := by
    simp only [N, k.isLt, dite_true, Fin.eta]
  have h1 := h Ω T hT K ε hε (R × D) Unit N (fun k hk => by
    simp only [N, hk, dite_true]
    exact (hN ⟨k,hk⟩).comp column)
  have h2 (ω : Ω) : norm 2 (∑ k, θ ω k • B ω k) = norm 4 (∑ k ∈ range K, ε k ω • N k ω) := by
    rw [← norm_column]
    congr 1
    refine Matrix.ext fun p q => ?_
    rw [Matrix.sum_apply, sum_range]
    simp only [column, of_apply, hN', Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    exact sum_congr rfl fun k _ => by rw [hθ]; ring
  simp only [h2]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hr' : (0:ℝ) < 4*r := by positivity
  have h10 := T.moment_smul hr' 3 fun ω => norm 2 (noiseRows (θ ω) (B ω))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3)] at h10
  rw [← h10]
  refine Schatten.Tree.moment_mono hr'.le fun ω => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, ?_⟩)
  rw [sq_abs, mul_pow, norm_two_sq]
  let S := ∑ k : Fin K, norm 2 (c k ω • B ω k) ^ 2
  have h3 : norm 2 (∑ k ∈ range K, (N k ω)ᵀ * N k ω) ≤ S := by
    refine (Schatten.norm_sum_le (by norm_num) _ _).trans ?_
    rw [sum_range]
    refine sum_le_sum fun k _ => ?_
    rw [norm_transpose_mul_self (by norm_num), hN', show (2:ℝ)*2 = 4 by norm_num, norm_column]
  have h4 : norm 2 (∑ k ∈ range K, N k ω * (N k ω)ᵀ) ≤ S := by
    refine (Schatten.norm_sum_le (by norm_num) _ _).trans ?_
    rw [sum_range]
    refine sum_le_sum fun k _ => ?_
    have h5 := norm_transpose_mul_self (p := 2) (by norm_num) (N k ω)ᵀ
    rw [transpose_transpose] at h5
    rw [h5, Schatten.norm_transpose (by norm_num), hN', show (2:ℝ)*2 = 4 by norm_num, norm_column]
  have h6 : S ≤ 4 * ∑ p : Fin K × R, ∑ q, noiseRows (θ ω) (B ω) p q ^ 2 := by
    rw [mul_sum, Fintype.sum_prod_type]
    refine sum_le_sum fun k _ => ?_
    rw [norm_two_sq]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    have he := hε.lower k k.isLt ω
    simp only [of_apply, noiseRows, Matrix.smul_apply, smul_eq_mul, hθ]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (c k ω * B ω k x q))]
  have h7 : 0 ≤ ∑ p : Fin K × R, ∑ q, noiseRows (θ ω) (B ω) p q ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The moments of the martingale part of the third cumulants. -/
theorem three_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}, T.Regular κ →
      ∀ {K : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε → ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ}
        (s : V → ℕ) (I : V → Prop), (∀ k ω, (F ω).θ k = ε k ω * c k ω) →
        (∀ k : Fin K, T.Known k.val fun ω => c k ω • coefThree (F ω) s k) →
        T.moment (4*r) (fun ω => norm 2 (keep (fun x _ => I x) ((F ω).noiseThree s))) ≤
          C * T.moment (4*r) fun ω => norm 2 (keep (fun p _ => I p.2) (rowsThree (F ω) s)) := by
  obtain ⟨C,hC,h⟩ := square_moment r hr hκ
  refine ⟨C, hC, fun {Ω V} _ _ _ {T} hT {K ε} hε {F c} s I hθ hN => ?_⟩
  have h1 := h hT hε (θ := fun ω => (F ω).θ)
    (B := fun ω k => keep (fun x (_ : V × V) => I x) (coefThree (F ω) s k)) hθ fun k => by
      have h2 := (hN k).comp (keep fun x (_ : V × V) => I x)
      simp only [keep_smul] at h2
      exact h2
  have h2 (ω : Ω) : ∑ k, (F ω).θ k • keep (fun x (_ : V × V) => I x) (coefThree (F ω) s k) =
      keep (fun x _ => I x) ((F ω).noiseThree s) := by
    refine Matrix.ext fun x p => ?_
    rw [Matrix.sum_apply]
    simp only [keep, of_apply, Matrix.smul_apply, smul_eq_mul, Flow.noiseThree, coefThree]
    split_ifs
    · exact sum_congr rfl fun k _ => by ring
    · simp
  have h3 (ω : Ω) : noiseRows (F ω).θ (fun k => keep (fun x (_ : V × V) => I x)
      (coefThree (F ω) s k)) = keep (fun p _ => I p.2) (rowsThree (F ω) s) := by
    refine Matrix.ext fun p q => ?_
    simp only [noiseRows, keep, of_apply, rowsThree]
    split_ifs
    · rfl
    · rw [mul_zero]
  simp only [h2, h3] at h1
  exact h1

/-- The moments of a mean over the phases. -/
theorem moment_root_le {Ω : Type} [Fintype Ω] (T : Schatten.Tree Ω) {r : ℕ} (hr : 1 ≤ r)
    {X : Fin m → Ω → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ u, T.moment (4*r) (X u) ≤ A) :
    T.moment (4*r) (fun ω => root fun u => X u ω) ≤ A := by
  have hr' : (0:ℝ) < 4*r := by positivity
  have hc : (4*r:ℝ) = ((2*(2*r) : ℕ) : ℝ) := by push_cast; ring
  rw [T.moment_le_iff hr' hA]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [root, univ_eq_empty, sum_empty, zero_div, Real.sqrt_zero, abs_zero,
      Real.zero_rpow hr'.ne', T.mean_const]
    exact Real.rpow_nonneg hA _
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 (ω : Ω) : |root fun u => X u ω| ^ (4*r:ℝ) ≤ ∑ u, (1/m:ℝ) * |X u ω| ^ (4*r:ℝ) := by
    rw [hc]
    simp only [Real.rpow_natCast]
    rw [pow_mul, sq_abs, root_sq, sum_div]
    have h3 := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : Fin m => (1/m:ℝ))
      (fun u => X u ω ^ 2) (fun _ _ => by positivity) (by simp [hm']) (fun _ _ => sq_nonneg _) (2*r)
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · congr 1
      exact sum_congr rfl fun u _ => by ring
    · exact sum_congr rfl fun u _ => by rw [pow_mul |X u ω|, sq_abs]
  refine (Schatten.Tree.mean_mono h1).trans ?_
  rw [T.mean_sum]
  simp only [T.mean_mul]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ((T.moment_le_iff hr' hA).mp (h u))
    (by positivity : (0:ℝ) ≤ 1/m)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
