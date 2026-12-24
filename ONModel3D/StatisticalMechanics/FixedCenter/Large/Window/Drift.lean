module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The change of the mean window reading between two positive fields,
uniform-phase-diagram/center/pressure.md, (5). The covariance with the total
spin is bounded by the two variances and integrated from a small field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open Response (tilt level continuous_tilt)

variable {N : ℕ+}

theorem abs_covariance_le_sqrt {I : Type*} [Fintype I] {H F G : (I → Spin N) → ℝ}
    (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    covariance H F G ^ 2 ≤ covariance H F F * covariance H G G := by
  have hexp (x : ℝ) : 0 ≤ covariance H G G * (x * x) + 2 * covariance H F G * x +
      covariance H F F := by
    have hS : Continuous fun σ => F σ + x * G σ := hF.add (continuous_const.mul hG)
    have h := covariance_self_nonneg hH hS
    have h1 : mean H (fun σ => F σ + x * G σ) = mean H F + x * mean H G := by
      rw [mean_add H hF (G := fun σ => x * G σ) (continuous_const.mul hG) hH, mean_const_mul]
    have h2 : mean H (fun σ => (F σ + x * G σ) * (F σ + x * G σ)) =
        mean H (fun σ => F σ * F σ) + (2 * x) * mean H (fun σ => F σ * G σ) +
          x^2 * mean H (fun σ => G σ * G σ) := by
      have e : (fun σ => (F σ + x * G σ) * (F σ + x * G σ)) = fun σ =>
          (F σ * F σ + 2 * x * (F σ * G σ)) + x^2 * (G σ * G σ) := by
        funext σ
        ring
      have c1 : Continuous fun σ => F σ * F σ + 2 * x * (F σ * G σ) :=
        (hF.mul hF).add (continuous_const.mul (hF.mul hG))
      rw [e, mean_add H c1 (G := fun σ => x^2 * (G σ * G σ)) (continuous_const.mul (hG.mul hG)) hH,
        mean_add H (F := fun σ => F σ * F σ) (G := fun σ => 2 * x * (F σ * G σ)) (hF.mul hF)
          (continuous_const.mul (hF.mul hG)) hH, mean_const_mul, mean_const_mul]
    rw [covariance, h1, h2] at h
    unfold covariance
    linarith only [h]
  have hd := discrim_le_zero hexp
  rw [discrim] at hd
  linarith only [hd]

variable {T : Type} [Fintype T] [AddCommGroup T] {β : ℝ} {p : Site →+ T} {i j e a : Fin N}

theorem hasDerivAt_level (β : ℝ) (p : Site →+ T) (e : Fin N) (s : ℝ) :
    HasDerivAt (fun s => (Fintype.card T : ℝ) * level β p e s)
      (covariance (tilt β p e s) (total e) (total e)) s := by
  have h := mean_deriv (Response.continuous_action (N := N) β p) (continuous_total e T)
    (continuous_total e T) s
  have he : (fun s : ℝ => mean (fun σ => action β p σ + s * total e σ) (total e)) =
      fun s => (Fintype.card T : ℝ) * level β p e s := funext fun s => Response.mean_total β p e s
  rw [he] at h
  exact h

theorem level_mono (β : ℝ) (p : Site →+ T) (e : Fin N) : Monotone (level β p e) := by
  have h : Monotone fun s => (Fintype.card T : ℝ) * level β p e s :=
    monotone_of_deriv_nonneg (fun s => (hasDerivAt_level β p e s).differentiableAt) fun s => by
      rw [(hasDerivAt_level β p e s).deriv]
      exact covariance_self_nonneg (continuous_tilt β p e s) (continuous_total e T)
  intro s s' hs
  exact le_of_mul_le_mul_left (h hs) (Nat.cast_pos.mpr Fintype.card_pos)

variable {X : Type} {P : Finset X} {W : X → Finset T} {w : X → Wave (T × Fin 2)} {k : ℕ}
  {A r C α : ℝ}

/-- The integral of the covariance bound over a range of positive fields. -/
theorem mean_reading_sub_le (hβ : 0 ≤ β) (hae : a ≠ e) (hV : WaveVariance β p i j e)
    (H : Windows P W w k A) (hA : 0 ≤ A) (hr : 0 < r) (hC : 0 ≤ C) (hα : 0 < α) {s h : ℝ}
    (hs : 0 < s) (hsh : s ≤ h) (hL : ∀ x, s ≤ x → x ≤ h → level β p e x ≤ C * x ^ α) :
    mean (tilt β p e h) (reading i j P w r) - mean (tilt β p e s) (reading i j P w r) ≤
      Real.sqrt (2 * C * P.card * Fintype.card T) * (A / r) * (2 / α) * h ^ (α / 2) := by
  let K := Real.sqrt (2 * C * P.card * Fintype.card T) * (A / r)
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hA hr.le)
  have hF := continuous_window_reading (N := N) i j P w r
  have hS := continuous_total (N := N) e T
  let B (x : ℝ) : ℝ := K * (2 / α) * x ^ (α / 2)
  let g (x : ℝ) : ℝ := mean (tilt β p e x) (reading i j P w r)
  have hg (x : ℝ) : HasDerivAt g (covariance (tilt β p e x) (reading i j P w r) (total e)) x :=
    mean_deriv (Response.continuous_action (N := N) β p) hF hS x
  have hB (x : ℝ) (hx : 0 < x) : HasDerivAt B (K * x ^ (α / 2 - 1)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hx.ne')).const_mul
      (K * (2 / α))).congr_deriv ?_
    field_simp
  have hb (x : ℝ) (h1 : s ≤ x) (h2 : x ≤ h) :
      covariance (tilt β p e x) (reading i j P w r) (total e) ≤ K * x ^ (α / 2 - 1) := by
    have hx : 0 < x := hs.trans_le h1
    have hv := covariance_reading_le hV H hA hr hx le_rfl
      (by rw [zero_mul, mul_zero]; positivity)
    simp only [zero_mul, add_zero] at hv
    have hv : covariance (tilt β p e x) (reading i j P w r) (reading i j P w r) ≤
        2 / x * (P.card * (A / r)^2) := hv
    have hu : covariance (tilt β p e x) (total e) (total e) ≤
        Fintype.card T * (C * x ^ α / x) := by
      refine (Response.variance_total_le β p hβ hae hx).trans ?_
      have := hL x h1 h2
      gcongr
    have h3 := abs_covariance_le_sqrt (continuous_tilt β p e x) hF hS
    have h4 : 0 ≤ covariance (tilt β p e x) (total e) (total e) :=
      covariance_self_nonneg (continuous_tilt β p e x) hS
    have h5 : covariance (tilt β p e x) (reading i j P w r) (total e) ^ 2 ≤
        (K * x ^ (α / 2 - 1))^2 := by
      refine (h3.trans (mul_le_mul hv hu h4 (by positivity))).trans_eq ?_
      have e1 : (x ^ (α / 2 - 1))^2 = x ^ α / x / x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_div, ← sq, ← Real.rpow_natCast x 2,
          ← Real.rpow_sub hx]
        congr 1
        push_cast
        ring
      rw [mul_pow, e1, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact abs_le_of_sq_le_sq' h5 (mul_nonneg hK (Real.rpow_nonneg hx.le _)) |>.2
  have hmono := monotoneOn_of_deriv_nonneg (f := fun x => B x - g x) (convex_Icc s h)
    (fun x hx => ((hB x (hs.trans_le hx.1)).fun_sub (hg x)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact ((hB x (hs.trans hx.1)).fun_sub (hg x)).differentiableAt.differentiableWithinAt)
    fun x hx => by
      rw [interior_Icc] at hx
      rw [((hB x (hs.trans hx.1)).fun_sub (hg x)).deriv]
      exact sub_nonneg.mpr (hb x hx.1.le hx.2.le)
  have h6 := hmono (Set.left_mem_Icc.mpr hsh) (Set.right_mem_Icc.mpr hsh) hsh
  have h7 : 0 ≤ B s := by positivity
  change B s - g s ≤ B h - g h at h6
  change g h - g s ≤ B h
  linarith only [h6, h7]

/-- A bound at the dyadic multiples of one field gives a bound on a whole range. -/
theorem level_le_of_dyadic (hC : 0 ≤ C) (hα : 0 ≤ α) (hα1 : α ≤ 1) {s h : ℝ} (hs : 0 < s)
    (hh : 2 * h ≤ 1) {n : ℕ} (hn : h / s < 2 ^ n)
    (hL : ∀ m ∈ Finset.range (n+1), s * 2 ^ m ≤ 1 → level β p e (s * 2 ^ m) ≤ C * (s * 2 ^ m) ^ α)
    {x : ℝ} (hsx : s ≤ x) (hx : x ≤ h) : level β p e x ≤ 2 * C * x ^ α := by
  have hx0 : 0 < x := hs.trans_le hsx
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near ((one_le_div hs).mpr hsx) (one_lt_two (α := ℝ))
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs] at h2
  have hm : m < n := by
    have h3 : (2:ℝ)^m < 2^n := by
      refine lt_of_le_of_lt ?_ hn
      rw [le_div_iff₀ hs]
      exact h1.trans hx
    exact (pow_lt_pow_iff_right₀ one_lt_two).mp h3
  have h4 : s * 2 ^ (m+1) ≤ 2 * x := by rw [pow_succ]; linarith only [h1]
  have h5 := hL (m+1) (Finset.mem_range.mpr (Nat.succ_lt_succ hm)) (h4.trans (by linarith only [hx, hh]))
  refine (level_mono β p e (by linarith only [h2] : x ≤ s * 2 ^ (m+1))).trans (h5.trans ?_)
  have h6 : (s * 2 ^ (m+1)) ^ α ≤ 2 * x ^ α := by
    refine (Real.rpow_le_rpow (by positivity) h4 hα).trans ?_
    rw [Real.mul_rpow two_pos.le hx0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
  calc C * (s * 2 ^ (m+1)) ^ α ≤ C * (2 * x ^ α) := mul_le_mul_of_nonneg_left h6 hC
    _ = 2 * C * x ^ α := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
