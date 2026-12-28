module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-! Keep the temperature fixed along each finite transport path.
A traversal of k aperture bands precedes the limit in the row index.
The initial time can depend on k, and there is no uniform threshold
in the row index over all real times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Filter
open scoped Topology

open Set (Icc)
open Equator.Window (Secant Direction arm table aperture arm_bounds band_step aperture_succ)
open Real (exp pi_pos)

variable {M : ℕ → ℕ → ℝ → ℝ} {w : ℕ → ℝ} {D : ℝ}

/-- One fixed aperture can be chosen after the local estimates
start to apply, with a bound independent of the time offset. -/
def FixedAperture (M : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ᶠ k in atTop, ∃ B : ℝ, ∀ s : ℝ, ∀ᶠ i in atTop, |M i k s| ≤ B

theorem fixed_ceiling (hb : FixedAperture M) (hw : Summable w)
    (hs : ∀ᶠ k in atTop, ∀ s : ℝ, ∀ᶠ i in atTop,
      M i (k+1) s ≤ M i k s ∧ M i k s ≤ M i (k+1) (s + D) + w k) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ s : ℝ, ∀ᶠ i in atTop, |M i k s| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  obtain ⟨n, ⟨B, hB⟩, hn⟩ := (hb.and_eventually (eventually_ge_atTop N)).exists
  have h (k : ℕ) (hk : n ≤ k) (s : ℝ) :
      ∀ᶠ i in atTop, |M i k s| ≤ B + ∑ j ∈ Finset.Ico n k, |w j| := by
    induction k, hk using Nat.le_induction generalizing s with
    | base => simpa using hB s
    | succ k hk ih =>
      have hs' := hN k (hn.trans hk)
      rw [Finset.sum_Ico_succ_top hk]
      filter_upwards [ih s, ih (s - D), hs' s, hs' (s - D)] with i ha hb' hu hl
      rw [sub_add_cancel] at hl
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hb').1, hl.2, le_abs_self (w k)],
        by linarith only [(abs_le.mp ha).2, hu.1, abs_nonneg (w k)]⟩
  refine ⟨B + ∑' j, |w j|, ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk s
  exact (h k hk s).mono fun _ hi => hi.trans (add_le_add le_rfl
    (hw.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)))

variable {F : ℕ → ℝ × ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {z c C : ℝ}
  {t : ℕ → ℝ} {e : ℕ → ℝ}

/-- A row table viewed at a fixed offset from its own physical clock. -/
def reading (F : ℕ → ℝ × ℝ → ℝ) (z : ℝ) (t : ℕ → ℝ) (i k : ℕ) (s : ℝ) : ℝ :=
  table (F i) z k (t i + s)

def loss (C : ℝ) (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.pi / 2 * e k + C * exp (-(1 / 2) * k)

theorem summable_loss (C : ℝ) (he : Summable e) : Summable (loss C e) :=
  (he.mul_left _).add (Equator.Window.summable_lossRate C (half_pos zero_lt_one))

/-- The comparison uses only one bounded interval at each step.
The threshold in the lattice row may depend on its two endpoints. -/
theorem sweep (hf : ∀ᶠ i in atTop, Secant (F i) (g i) z c C)
    (hc : 0 < c) (he : Summable e) (hb : FixedAperture (reading F z t))
    (hl : ∀ᶠ k in atTop, ∀ a b : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
      -e k ≤ g i (arm k) (t i + s)) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ s : ℝ, ∀ᶠ i in atTop, |reading F z t i k s| ≤ B := by
  let D := 16 / c
  have hD : 0 ≤ D := by unfold D; positivity
  refine fixed_ceiling (D := D) hb ((summable_loss C he).mul_left D) ?_
  filter_upwards [hl] with k hk s
  filter_upwards [hf, hk s (s+D)] with i hi h
  have hrect (r : ℝ) (hr : r ∈ Icc (t i + s) (t i + s + D))
      (y : ℝ) (hy : y ∈ Icc (aperture z k - 16) (aperture z k)) :
      Direction (F i) c (loss C e k) r y := by
    have h₀ : y ≤ z := hy.2.trans
      (sub_le_self _ (mul_nonneg (by norm_num) (Nat.cast_nonneg k)))
    obtain ⟨hx, hv, he'⟩ := arm_bounds hi.small hy.2
    have hlow := h (r - t i) ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
    rw [add_comm (t i), sub_add_cancel] at hlow
    refine ⟨hi.diff _ _ h₀, hi.angular _ _ h₀, ?_⟩
    apply le_trans _ (hi.lower r y _ h₀ hx hv)
    unfold loss
    linarith only [mul_le_mul_of_nonneg_left hlow (half_pos pi_pos).le,
      mul_le_mul_of_nonneg_left he' hi.error]
  simpa only [reading, table, aperture_succ, add_assoc] using
    band_step hrect hD (div_mul_cancel₀ 16 hc.ne').ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
