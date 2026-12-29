module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Midpoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Midpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial norm which is log-convex in the logarithmic radius controls
the plane mirrors at a peak. Mirror and radial norm need only agree up to
one constant and one fixed change of radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal)
open Speed (exponential error)
open Set MeasureTheory Real
open scoped Topology

/-- Readings `M i u` at logarithmic distance `u` seen by a radial norm `g`. -/
structure RadialNorm (M : ℕ → ℝ → ℝ) (C a : ℝ) (g : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ g u
  positive : 0 < g (-a)
  convex : ∀ u v : ℝ, g u ^ 2 ≤ g (u+v) * g (u-v)
  upper : ∀ᶠ i in atTop, M i 0 ≤ C * g (-a)
  lower : ∀ u : ℝ, 0 < g (u+a) → ∀ᶠ i in atTop, g (u+a) ≤ C * M i u

variable {M : ℕ → ℝ → ℝ} {C a : ℝ} {g : ℝ → ℝ}

theorem RadialNorm.midpoint (h : RadialNorm M C a g) (hM : ∀ i, 0 ≤ M i 0) (y : ℝ) :
    ∀ᶠ i in atTop, M i 0 ^ 2 ≤ C^4 * M i y * M i (-y-4*a) := by
  have hc := h.convex (-a) (y+2*a)
  rw [show -a+(y+2*a) = y+a by ring,show -a-(y+2*a) = -y-4*a+a by ring] at hc
  have hp : 0 < g (y+a) * g (-y-4*a+a) := (pow_pos h.positive 2).trans_le hc
  have h₁ : 0 < g (y+a) := pos_of_mul_pos_left hp (h.nonneg _)
  have h₂ : 0 < g (-y-4*a+a) := pos_of_mul_pos_right hp (h.nonneg _)
  filter_upwards [h.upper,h.lower y h₁,h.lower _ h₂] with i h₀ hy hz
  calc
    _ ≤ (C * g (-a))^2 := pow_le_pow_left₀ (hM i) h₀ 2
    _ = C^2 * g (-a)^2 := by ring
    _ ≤ C^2 * ((C * M i y) * (C * M i (-y-4*a))) := mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul hy hz h₂.le (h₁.le.trans hy))) (sq_nonneg C)
    _ = _ := by ring

variable {V : ℝ → Raw} {t₀ β : ℝ} {T : Template (signal V)}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {Z : Type*} [TopologicalSpace Z]
    {Y : ℝ → Z} {F : Set Z}

/-- It suffices to find the radial norm on a subsequence of each sequence
of peaks, in units of the peak itself. -/
theorem balanced_of_radial (hC : 0 < C) (ha : 0 ≤ a)
    (h : ∀ ν ∈ Ioc (0:ℝ) 1, ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      (∀ i, exponential (signal V) t₀ ν (s i) ≤ 2 * signal V (s i)) →
      (∀ i, error β (s i) ≤ signal V (s i)) →
      ∀ P ∈ F, Tendsto (Y ∘ s) atTop (𝓝 P) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ g : ℝ → ℝ, RadialNorm (fun i u =>
        Shell.mirror μ (T.X (s (k i))) (terminal (s (k i) + u)) / signal V (s (k i))) C a g) :
    Balanced μ T Y F t₀ β := by
  refine ⟨C^4,by positivity,4*a,by positivity,fun ν hν s hs hp he P hP hl y => ?_⟩
  obtain ⟨k,hk,g,hg⟩ := h ν hν s hs hp he P hP hl
  have hb (i : ℕ) : 0 < signal V (s i) := (Speed.error_pos _ _).trans_le (he i)
  have hm := hg.midpoint (fun i => div_nonneg (Shell.mirror_nonneg ..) (hb _).le) y
  refine hk.tendsto_atTop.frequently ((hm.mono fun i hi => ?_).frequently)
  rw [add_zero,div_pow,div_le_iff₀ (pow_pos (hb _) 2)] at hi
  rw [show s (k i) - y - 4*a = s (k i) + (-y-4*a) by ring]
  refine hi.trans_eq ?_
  have := (hb (k i)).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
