module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A power bound for the finite-arm secant yields a common exponential
loss across the full band of moving apertures. The late-time threshold is
chosen separately for each arm before taking the running maximum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Filter Real Set
open scoped Topology

/-- Relative length used for all apertures in the i-th band. -/
def arm (i : ℕ) : ℝ := exp (-(i : ℝ))

theorem aperture_exp (z : ℝ) (i : ℕ) :
    exp (aperture z i) = exp z * arm i ^ 16 := by
  rw [arm, ← exp_natCast_mul, ← exp_add]
  norm_num [aperture, sub_eq_add_neg]

theorem arm_tendsto : Tendsto arm atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop,
      Eventually.of_forall fun _ => exp_pos _⟩

variable {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ} {z c C A γ x : ℝ}

theorem arm_bounds {i : ℕ} (hz : z ≤ 0) (hx : x ≤ aperture z i) :
    exp x ^ (1 / 16 : ℝ) ≤ arm i ∧ arm i ≤ 1 ∧
    exp x ^ (1 / 32 : ℝ) ≤ exp (-(1 / 2) * i) := by
  unfold aperture at hx
  rw [rpow_def_of_pos (exp_pos x), rpow_def_of_pos (exp_pos x), log_exp, arm,
    exp_le_exp, exp_le_one_iff, exp_le_exp]
  exact ⟨by linarith only [hx, hz], neg_nonpos.mpr (Nat.cast_nonneg i),
    by linarith only [hx, hz]⟩

/-- The extra unit in the coefficient allows a strict comparison with
the liminf. No uniform time threshold over all small arms is needed. -/
theorem secant_threshold
    (h : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(A * v ^ γ) ≤ liminf (G v) atTop) :
    ∃ T : ℕ → ℝ, Monotone T ∧ ∀ᶠ i in atTop, ∀ s : ℝ, T i ≤ s →
      -lossRate (A + 1) γ i ≤ G (arm i) s := by
  have hsel : ∀ᶠ i in atTop, ∃ t : ℝ, ∀ s : ℝ, t ≤ s →
      -lossRate (A + 1) γ i ≤ G (arm i) s := by
    filter_upwards [arm_tendsto.eventually h] with i hi
    have hi' : -lossRate (A + 1) γ i < liminf (G (arm i)) atTop := by
      apply lt_of_lt_of_le _ hi.2
      have he : arm i ^ γ = exp (-γ * i) := by
        rw [arm, rpow_def_of_pos (exp_pos _), log_exp]
        congr 1
        ring
      rw [lossRate, he]
      linarith only [exp_pos (-γ * i)]
    exact eventually_atTop.mp ((eventually_lt_of_lt_liminf hi' hi.1).mono fun _ hlt => hlt.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsel
  choose! t ht using hN
  have hr (i : ℕ) : (Finset.range (i + 1)).Nonempty :=
    ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  let T (i : ℕ) := (Finset.range (i + 1)).sup' (hr i) t
  refine ⟨T, fun i j hij => Finset.sup'_mono t
    (Finset.range_mono (Nat.succ_le_succ hij)) (hr i), ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi s hs
  have hle : t i ≤ T i := Finset.le_sup' t (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact ht i hi s (hle.trans hs)

/-- Local differential inequality after discarding the nonnegative work
and weighted remainder. F is expressed in the logarithm of the aperture. -/
structure Secant (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ → ℝ) (z c C : ℝ) : Prop where
  small : z ≤ 0
  speed : 0 ≤ c
  error : 0 ≤ C
  diff : ∀ s x : ℝ, x ≤ z → DifferentiableAt ℝ F (s, x)
  angular : ∀ s x : ℝ, x ≤ z → 0 ≤ fderiv ℝ F (s, x) (0, 1)
  lower : ∀ s x v : ℝ, x ≤ z → exp x ^ (1 / 16 : ℝ) ≤ v → v ≤ 1 →
    π / 2 * G v s - C * exp x ^ (1 / 32 : ℝ) ≤
      fderiv ℝ F (s, x) (1, 0) - c * fderiv ℝ F (s, x) (0, 1)

namespace Secant

theorem angle_of_lower (h : Secant F G z c C) {T : ℕ → ℝ} (hm : Monotone T)
    (hA : 0 ≤ A)
    (hl : ∀ᶠ i in atTop, ∀ s : ℝ, T i ≤ s → -lossRate A γ i ≤ G (arm i) s) :
    Angle F z c T (lossRate (π / 2 * A + C) (min γ (1 / 2))) := by
  refine ⟨hm, h.speed, ?_⟩
  filter_upwards [hl] with i hi s hs x hx
  have hix : x ≤ z := hx.2.trans (sub_le_self _ (mul_nonneg (by norm_num) (Nat.cast_nonneg i)))
  obtain ⟨hv, hv', htail⟩ := arm_bounds h.small hx.2
  refine ⟨h.diff _ _ hix, h.angular _ _ hix, le_trans ?_ (h.lower s x (arm i) hix hv hv')⟩
  have hmono {a b : ℝ} (hab : a ≤ b) : exp (-b * i) ≤ exp (-a * i) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Nat.cast_nonneg i))
  have h₁ := mul_le_mul_of_nonneg_left (hi s hs) (half_pos pi_pos).le
  have h₂ := mul_le_mul_of_nonneg_left (hmono (min_le_left γ (1 / 2)))
    (mul_nonneg (half_pos pi_pos).le hA)
  have h₃ := mul_le_mul_of_nonneg_left (htail.trans (hmono (min_le_right γ (1 / 2)))) h.error
  unfold lossRate at h₁ ⊢
  linarith only [h₁, h₂, h₃]

/-- A fixed power lower bound on the finite-arm readings gives both
the fixed time slope and the moving aperture estimate through one Angle. -/
theorem angle (h : Secant F G z c C) (hA : 0 ≤ A)
    (hl : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(A * v ^ γ) ≤ liminf (G v) atTop) :
    ∃ T, Angle F z c T (lossRate (π / 2 * (A + 1) + C) (min γ (1 / 2))) := by
  obtain ⟨T, hm, ht⟩ := secant_threshold hl
  exact ⟨T, h.angle_of_lower hm (add_nonneg hA zero_le_one) ht⟩

end Secant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
end
