module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Cover

/-! One nonnegative function controls every interval, all times, and all nonempty
orders up to six. Its expectation is polynomial even for microscopic intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R k r n : ℕ} {A B u v : ℝ} {p : ℤ} {D : Finset Site}

/-- A single normalized contribution. -/
def fee (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)
    (n : ℕ) (D : Finset Site) (k : ℕ) (z : Cap.Index R) (σ : SpinConfiguration N) : ℝ :=
  1/((Cap.Index.width z)^(1/4:ℝ))^(2*n) * expense ν p n
    (Fintype.piFinset (firstBand D k (Cap.Index.left z) (Cap.Index.width z) R))
    (appellAt i j ν R) σ

/-- Sum of the normalized contributions covering all marked intervals. -/
def toll (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)
    (n R : ℕ) (D : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  1 + ∑ l : Fin 6, ∑ z : Cap.Index R, fee i j ν p n D (l.val+1) z σ

theorem fee_tame (z : Cap.Index R) : Tame (fee i j ν p n D k z) :=
  (Screen.tame_const _).mul (expense_tame (fun _ => tame_appell _))

theorem fee_nonneg (z : Cap.Index R) (σ : SpinConfiguration N) : 0 ≤ fee i j ν p n D k z σ := by
  have hz := Cap.Index.pos z
  exact mul_nonneg (by positivity) (expense_nonneg _)

theorem toll_tame : Tame (toll i j ν p n R D) :=
  Screen.tame_add (Screen.tame_const 1) (Screen.tame_sum univ fun _ _ =>
    Screen.tame_sum univ fun z _ => fee_tame z)

theorem toll_one (σ : SpinConfiguration N) : 1 ≤ toll i j ν p n R D σ :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => fee_nonneg _ _)

theorem fee_le (l : Fin 6) (z : Cap.Index R) (σ : SpinConfiguration N) :
    fee i j ν p n D (l.val+1) z σ ≤ toll i j ν p n R D σ := by
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  let f (m : Fin 6) (y : Cap.Index R) := fee i j ν p n D (m.val+1) y σ
  have h₁ (m : Fin 6) (y : Cap.Index R) : 0 ≤ f m y := fee_nonneg y σ
  have h₂ := single_le_sum (f := f l) (fun y _ => h₁ l y) (mem_univ z)
  have h₃ := single_le_sum (f := fun m => ∑ y, f m y)
    (fun m _ => sum_nonneg fun y _ => h₁ m y) (mem_univ l)
  exact h₂.trans h₃

theorem width_gain (hn : 6 ≤ n) (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    1/(u^(1/4:ℝ))^(2*n) * (v * Real.sqrt u)^(2*n) ≤ v^(2*n)*u^3 := by
  have h₁ : Real.sqrt u = u^(1/4:ℝ) * u^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hu]
    norm_num
  rw [mul_pow,h₁,mul_pow,mul_left_comm,one_div,← mul_assoc _ (_^(2*n)) (_^(2*n))]
  have h₂ : 0 < u^(1/4:ℝ) := by positivity
  rw [inv_mul_cancel₀ (pow_ne_zero _ h₂.ne'),one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_mul_natCast hu.le,← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge hu hu' ?_
  have h₃ : (6:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith


theorem Price.fee (h : Price i j ν A R r (2*n) p D B) (hn : 6 ≤ n) (hr : 216 ≤ r)
    (hB : 0 ≤ B) (l : Fin 6) (z : Cap.Index R) :
    (∫ σ, Terminal.fee i j ν p n (ahead D A R r p) (l.val+1) z σ ∂ν.toMeasure) ≤
      ((r:ℝ)^(6*B))^(2*n) * Cap.Index.width z ^ 3 := by
  let k := l.val+1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hk' : k ≤ 6 := l.isLt
  let S := firstBand (ahead D A R r p) k (Cap.Index.left z) (Cap.Index.width z) R
  have h₁ := h k hk (by omega) S (fun a => firstBand_sub a) _ _ (Cap.Index.ge z)
    (Cap.Index.le z) ⟨0,hk⟩ (fun _ hx => firstBand_mark hk hx)
  have h₂ : (r:ℝ)^(B*k) ≤ (r:ℝ)^(6*B) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r))
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hk' : (k:ℝ) ≤ 6) hB).trans_eq (mul_comm _ _))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))
  have h₄ := (integral_expense (p := p) (i := i) (j := j) (ν := ν) (R := R)
    (by omega : 1 ≤ n) S).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₃ _)
  have hz := Cap.Index.pos z
  unfold Terminal.fee
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity :
    (0:ℝ) ≤ 1 / (Cap.Index.width z ^ (1/4:ℝ))^(2*n))).trans
      (width_gain hn hz (Cap.Index.le z) (by positivity))

theorem toll_budget (hn : 6 ≤ n) (hr : 216 ≤ r) (hB : 0 ≤ B) :
    1 + 6*(((r:ℝ)^(6*B))^(2*n) * 128) ≤ ((r:ℝ)^(6*B+2))^(2*n) := by
  have hr' : (216:ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by linarith
  have h₁ : 1 ≤ ((r:ℝ)^(6*B))^(2*n) := one_le_pow₀ (Real.one_le_rpow hr₁ (by positivity))
  have h₂ : 769 ≤ ((r:ℝ)^2)^(2*n) :=
    (by nlinarith : (769:ℝ) ≤ (r:ℝ)^2).trans
      (le_self_pow₀ (one_le_pow₀ hr₁) (by omega))
  rw [Real.rpow_add (by linarith : (0:ℝ) < r),Real.rpow_two,mul_pow]
  nlinarith

theorem Price.toll (h : Price i j ν A R r (2*n) p D B) (hn : 6 ≤ n) (hr : 216 ≤ r)
    (hB : 0 ≤ B) :
    (∫ σ, Terminal.toll i j ν p n R (ahead D A R r p) σ ∂ν.toMeasure) ≤
      ((r:ℝ)^(6*B+2))^(2*n) := by
  let f (l : Fin 6) (z : Cap.Index R) := Terminal.fee i j ν p n (ahead D A R r p) (l.val+1) z
  have hf (l) (z) : Integrable (f l z) ν.toMeasure := (fee_tame z).integrable
  have ht (l) : Integrable (fun σ => ∑ z, f l z σ) ν.toMeasure :=
    integrable_finsetSum _ fun z _ => hf l z
  change (∫ σ, 1 + ∑ l, ∑ z, f l z σ ∂ν.toMeasure) ≤ _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun l _ => ht l),
    integral_finsetSum _ fun l _ => ht l,integral_const,probReal_univ,one_smul]
  refine le_trans (add_le_add_right ?_ _) (toll_budget hn hr hB)
  let v := ((r:ℝ)^(6*B))^(2*n)
  have h₁ (l : Fin 6) : (∫ σ, ∑ z, f l z σ ∂ν.toMeasure) ≤ v * 128 := by
    rw [integral_finsetSum _ fun z _ => hf l z]
    refine (sum_le_sum fun z _ => h.fee hn hr hB l z).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Cap.Index.sum_width R) (by positivity)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    (sum_le_sum (s := univ) fun l _ => h₁ l)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
