module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Iterating a contraction whose second argument is only known up to a factor
two, moderate.md, section 8, item 4. In the logarithmic variable the second
argument is a fixed fraction of the first up to a bounded shift. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter
open scoped Topology

/-- A nonnegative function which is a contraction of an earlier value, up to an error
which vanishes at infinity, vanishes at infinity. -/
theorem tendsto_of_step {H g next : ℝ → ℝ} {c b r S : ℝ} (hc : 0 < c) (hb : 0 < b) (hb1 : b < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hS : 0 < S) (h0 : ∀ s, 0 ≤ s → 0 ≤ H s)
    (hB : ∀ T : ℝ, ∃ A : ℝ, ∀ s, 0 ≤ s → s ≤ T → H s ≤ A) (hg : Tendsto g atTop (𝓝 0))
    (hl : ∀ s, S ≤ s → c * s ≤ next s) (hu : ∀ s, S ≤ s → next s ≤ b * s)
    (h : ∀ s, S ≤ s → H s ≤ r * H (next s) + g s) : Tendsto H atTop (𝓝 0) := by
  have hr' : 0 < 1 - r := sub_pos.mpr hr1
  have hbpos (n : ℕ) : 0 < (b⁻¹)^n := pow_pos (inv_pos.mpr hb) n
  have hb2 : 1 < b⁻¹ := (one_lt_inv₀ hb).mpr hb1
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds zero_lt_one))
  let T := max S₁ S
  have hT : 0 < T := hS.trans_le (le_max_right _ _)
  obtain ⟨A₀, hA₀⟩ := hB T
  let A := max A₀ (1 / (1 - r))
  have hA0 : 0 ≤ A := (one_div_pos.mpr hr').le.trans (le_max_right _ _)
  have hAB : r * A + 1 ≤ A := by
    have hh := (div_le_iff₀ hr').mp (le_max_right A₀ (1 / (1 - r)))
    change 1 ≤ A * (1 - r) at hh
    linarith only [hh]
  have hstep {n : ℕ} {s x : ℝ} (hs : s ≤ (b⁻¹)^(n+1) * x) : b * s ≤ (b⁻¹)^n * x := by
    rwa [pow_succ', mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hb, mul_comm] at hs
  have hbound (n : ℕ) : ∀ s, 0 ≤ s → s ≤ (b⁻¹)^n * T → H s ≤ A := by
    induction n with
    | zero =>
      intro s hs h1
      rw [pow_zero, one_mul] at h1
      exact (hA₀ s hs h1).trans (le_max_left _ _)
    | succ n ih =>
      intro s hs h1
      rcases le_total s T with h2 | h2
      · exact (hA₀ s hs h2).trans (le_max_left _ _)
      · have h3 : S ≤ s := (le_max_right _ _).trans h2
        have hh := ih (next s) ((mul_nonneg hc.le hs).trans (hl s h3)) ((hu s h3).trans (hstep h1))
        exact (h s h3).trans ((add_le_add (mul_le_mul_of_nonneg_left hh hr0)
          (hS₁ s ((le_max_left _ _).trans h2)).le).trans hAB)
  have hall (s : ℝ) (hs : 0 ≤ s) : H s ≤ A := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / T) hb2
    exact hbound n s hs ((div_le_iff₀ hT).mp hn.le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / 2 * (1 - r) := mul_pos (half_pos hε) hr'
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds hε'))
  let S' := max S₂ S
  have hS'0 : 0 < S' := hS.trans_le (le_max_right _ _)
  let e := max c⁻¹ 1
  have he1 : 1 ≤ e := le_max_right _ _
  have hback {n : ℕ} {s : ℝ} (hs : e^(n+1) * S' ≤ s) : e^n * S' ≤ c * s := by
    have hen : 0 ≤ e^n * S' := mul_nonneg (pow_nonneg (zero_le_one.trans he1) n) hS'0.le
    have h1 : c⁻¹ * (e^n * S') ≤ s := by
      refine le_trans ?_ hs
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hen
    rw [← div_eq_inv_mul, div_le_iff₀ hc] at h1
    linarith only [h1]
  have hfar (n : ℕ) : ∀ s, e^n * S' ≤ s → H s ≤ r^n * A + ε / 2 := by
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero, one_mul] at hs
      rw [pow_zero, one_mul]
      exact (hall s (hS'0.le.trans hs)).trans (le_add_of_nonneg_right (half_pos hε).le)
    | succ n ih =>
      intro s hs
      have h1 : S' ≤ s := (le_mul_of_one_le_left hS'0.le (one_le_pow₀ he1)).trans hs
      have h2 : S ≤ s := (le_max_right _ _).trans h1
      have hh := mul_le_mul_of_nonneg_left (ih (next s) ((hback hs).trans (hl s h2))) hr0
      have hg' := (hS₂ s ((le_max_left _ _).trans h1)).le
      refine (h s h2).trans ?_
      rw [pow_succ']
      linarith only [hh, hg']
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const A).eventually
    (gt_mem_nhds (by rw [zero_mul]; exact half_pos hε))).exists
  refine ⟨e^n * S', fun s hs => ?_⟩
  have hs0 : 0 ≤ s := (mul_nonneg (pow_nonneg (zero_le_one.trans he1) n) hS'0.le).trans hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 s hs0)]
  linarith only [hfar n s hs, hn]

/-- The recursion between a rotation and a rotation which is a fixed power up to a
factor two. -/
theorem tendsto_mul {f : ℝ → ℝ} {ρ b C δ K t₀ : ℝ} (hρ : 0 ≤ ρ) (hρb : ρ < b) (hb1 : b < 1)
    (hδ : 0 < δ) (ht₀ : 0 < t₀)
    (h0 : ∀ t, 0 < t → t ≤ 1 → 0 ≤ f t) (hK : ∀ t, 0 < t → t ≤ 1 → f t ≤ K)
    (h : ∀ t, 0 < t → t < t₀ → ∃ w, t^b ≤ w ∧ w ≤ 2 * t^b ∧ w ≤ 1 ∧ f t ≤ ρ * f w + C * t^δ) :
    Tendsto (fun s : ℝ => s * f (Real.exp (-s))) atTop (𝓝 0) := by
  have hb : 0 < b := hρ.trans_lt hρb
  let m := (ρ + b) / 2
  have hm0 : 0 < m := by unfold m; linarith only [hρ, hb]
  have hmb : m < b := by unfold m; linarith only [hρb]
  have hρm : ρ < m := by unfold m; linarith only [hρb]
  let S := max (max 1 (1 - Real.log t₀)) (Real.log 2 / (b - m))
  have hS1 : 1 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have ht (s : ℝ) (hs : S ≤ s) : Real.exp (-s) < t₀ := by
    rw [← Real.lt_log_iff_exp_lt ht₀]
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
    linarith only [this]
  choose! w hw using h
  let next (s : ℝ) := -Real.log (w (Real.exp (-s)))
  have hpow (s x : ℝ) : Real.exp (-s) ^ x = Real.exp (-(x * s)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hwp (s : ℝ) (hs : S ≤ s) : 0 < w (Real.exp (-s)) :=
    (Real.rpow_pos_of_pos (Real.exp_pos _) b).trans_le (hw _ (Real.exp_pos _) (ht s hs)).1
  have hu (s : ℝ) (hs : S ≤ s) : next s ≤ b * s := by
    have h1 := (hw _ (Real.exp_pos _) (ht s hs)).1
    rw [hpow] at h1
    have h2 := (Real.le_log_iff_exp_le (hwp s hs)).mpr h1
    change -Real.log _ ≤ _
    linarith only [h2]
  have hl (s : ℝ) (hs : S ≤ s) : m * s ≤ next s := by
    have h1 := (hw _ (Real.exp_pos _) (ht s hs)).2.1
    rw [hpow] at h1
    have h2 := Real.log_le_log (hwp s hs) h1
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := (div_le_iff₀ (sub_pos.mpr hmb)).mp ((le_max_right _ _).trans hs)
    change _ ≤ -Real.log _
    linarith only [h2, h3]
  have hu1 (s : ℝ) (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  refine tendsto_of_step (g := fun s => s * (C * Real.exp (-(δ * s)))) (next := next) (c := m)
    (b := b) (r := ρ / m) (S := S) hm0 hb hb1 (div_nonneg hρ hm0.le) ((div_lt_one hm0).mpr hρm)
    (zero_lt_one.trans_le hS1) (fun s hs => mul_nonneg hs (h0 _ (Real.exp_pos _) (hu1 s hs)))
    (fun T => ⟨|T| * |K|, fun s hs hT => ?_⟩) ?_ hl hu fun s hs => ?_
  · have h1 : f (Real.exp (-s)) ≤ |K| := (hK _ (Real.exp_pos _) (hu1 s hs)).trans (le_abs_self K)
    exact mul_le_mul (hT.trans (le_abs_self T)) h1 (h0 _ (Real.exp_pos _) (hu1 s hs)) (abs_nonneg T)
  · have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hδ)).const_mul (C / δ)
    rw [mul_zero] at hh
    refine hh.congr fun s => ?_
    simp only [Function.comp_apply, id_eq, pow_one]
    field_simp
  · have hs0 : 0 < s := (zero_lt_one.trans_le hS1).trans_le hs
    obtain ⟨-, -, h3, h4⟩ := hw _ (Real.exp_pos _) (ht s hs)
    have he : Real.exp (-next s) = w (Real.exp (-s)) := by
      change Real.exp (- -Real.log _) = _
      rw [neg_neg, Real.exp_log (hwp s hs)]
    have h5 : 0 ≤ f (w (Real.exp (-s))) := h0 _ (hwp s hs) h3
    have h6 := mul_le_mul_of_nonneg_left h4 hs0.le
    have h7 := mul_le_mul_of_nonneg_right (hl s hs) h5
    have h8 : s * (ρ * f (w (Real.exp (-s)))) ≤ ρ / m * (next s * f (w (Real.exp (-s)))) := by
      have h9 := mul_le_mul_of_nonneg_left h7 (div_nonneg hρ hm0.le)
      refine le_trans (le_of_eq ?_) h9
      field_simp
    change s * f _ ≤ ρ / m * (next s * f (Real.exp (-next s))) + _
    rw [he]
    rw [hpow] at h6
    linarith only [h6, h8]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
