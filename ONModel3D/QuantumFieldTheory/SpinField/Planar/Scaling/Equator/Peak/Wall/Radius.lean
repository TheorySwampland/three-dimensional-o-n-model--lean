module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The starting radius is selected using only the common bounds and
the desired error. It does not depend on the rate or the fixed field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Stress.Fixed Filter Set MeasureTheory Real
open scoped Topology

variable {b : ℝ → ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {T : Template b} {t a : ℕ → ℝ} {r ν θ : ℝ}

/-- Predictions normalized at the indicated sequence of positive
denominators. The mirror sees the propagated vector at the limiting
physical ratio, after contraction by the reflected heat operator. -/
structure Resolved (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (t a : ℕ → ℝ) (r : ℝ) (S : Radial ν) : Prop where
  wall : ∀ᶠ i in atTop, prediction (T.X (t i)) (initial r (t i)) ≤ T.A * a i / r ^ 5
  mirror : ∀ (k h : ℕ → ℕ), Tendsto k atTop atTop →
    (∀ᶠ i in atTop, 2 * initial r (t (k i)) ≤ h i ∧ h i ≤ terminal (t (k i))) →
    ∀ u ∈ Icc r 1, Tendsto (fun i => (h i : ℝ) / terminal (t (k i))) atTop (𝓝 u) →
    ∀ ε > 0, ∀ᶠ i in atTop,
      Shell.mirror μ (T.X (t (k i))) (h i) ≤ T.A * a (k i) * (S.size (log (u / r)) + ε)

theorem Resolved.observed {S : Radial ν} (h : Resolved μ T t a r S)
    (hν : ν ≤ 1) (hr : 0 < r) (ha : ∀ i, 0 < a i) :
    Observed μ T t a r (S.size 0) := by
  refine ⟨h.wall, ?_⟩
  intro k j hk hj u hu hl ε hε
  have hm := S.contract hν (log_nonneg ((one_le_div hr).mpr hu.1))
  exact (h.mirror k j hk hj u hu hl ε hε).mono fun i h' =>
    h'.trans (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl)
      (mul_nonneg T.pos.le (ha _).le))

def radius (D : Transfer μ) (T : Template b) (θ : ℝ) : ℝ :=
  min (1 / 4) (θ / (4 * factor D T))

theorem radius_mem (D : Transfer μ) (T : Template b) (hθ : 0 < θ) :
    radius D T θ ∈ Ioc (0 : ℝ) (1 / 4) := by
  have hc := factor_pos D T
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩

theorem Resolved.estimate {S : Radial ν} (D : Transfer μ)
    (h : Resolved μ T t a (radius D T θ) S) (hν : ν ≤ 1) (hθ : 0 < θ)
    (ht : Tendsto t atTop atTop) (ha : ∀ i, 0 < a i) :
    ∀ᶠ i in atTop, b (t i) / a i ≤ θ / 2 + factor D T * S.size 0 :=
  (h.observed hν (radius_mem D T hθ).1 ha).small D (radius_mem D T hθ) ht
    (Eventually.of_forall ha) (S.nonneg _) (min_le_right _ _)

/-- At a peak the terminal prediction is normalized by itself. The
starting vector therefore has a common positive norm. -/
theorem Resolved.initial_lower {S : Radial ν} (D : Transfer μ)
    (h : Resolved μ T t (b ∘ t) (radius D T 1) S) (hν : ν ≤ 1)
    (ht : Tendsto t atTop atTop) (hb : ∀ i, 0 < b (t i)) :
    1 / (2 * factor D T) ≤ S.size 0 := by
  obtain ⟨i, hi⟩ := (h.estimate D hν one_pos ht hb).exists
  rw [Function.comp_apply, div_self (hb i).ne'] at hi
  rw [div_le_iff₀ (mul_pos two_pos (factor_pos D T))]
  linarith only [hi]

def comparison (D : Transfer μ) (T : Template b) (θ : ℝ) : ℝ :=
  factor D T * exp (-(4 * log (radius D T θ)))

theorem comparison_pos (D : Transfer μ) (T : Template b) (θ : ℝ) :
    0 < comparison D T θ := mul_pos (factor_pos D T) (exp_pos _)

/-- For a moving rate the spectral limit has exact degree four.
Read the starting vector at unit radius before applying the Ward
gradient bound. -/
theorem Resolved.at_unit {S : Radial 0} (D : Transfer μ)
    (h : Resolved μ T t a (radius D T θ) S) (hθ : 0 < θ)
    (ht : Tendsto t atTop atTop) (ha : ∀ i, 0 < a i) :
    ∀ᶠ i in atTop, b (t i) / a i ≤ θ / 2 +
      comparison D T θ * S.size (-log (radius D T θ)) := by
  have hz : comparison D T θ * S.size (-log (radius D T θ)) =
      factor D T * S.size 0 := by
    rw [S.exact_four, comparison, mul_assoc, ← mul_assoc (exp _), ← exp_add,
      mul_neg, neg_neg, neg_add_cancel, exp_zero, one_mul]
  rw [hz]
  exact h.estimate D zero_le_one hθ ht ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
