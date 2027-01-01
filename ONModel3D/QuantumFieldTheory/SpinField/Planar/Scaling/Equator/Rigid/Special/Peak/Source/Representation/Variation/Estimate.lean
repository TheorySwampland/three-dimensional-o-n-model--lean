module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the signed affine lattice derivative by a fixed weighted integral before passing to the continuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

theorem estimate {G : Frame} {i : ℕ} {b h B K : ℝ} {z : Site}
    (hρ : 0 < G.ρ) (hA : IsBoundedObservable G.A)
    (hl : Continuous L) (hd : Continuous D) (h₀ : 0 < h) (hh : 4*h ≤ c i)
    (hc : c i ≤ 1) (hz : 10000000 ≤ ‖G.position z‖)
    (hr : ∀ p, D p ≠ 0 → ‖p‖ ≤ 1) (hi : Integrable (major D))
    (hB : ∀ q, |intensity d L q| ≤ B) (hK : 0 ≤ K)
    (hk : ∀ y, test (delta d L D 0) c i y ≠ 0 →
      |Wall.reading G b h z (window (intensity d L) i) L y| ≤ K * ‖y‖^(-(13/4:ℝ))) :
    |Tangent.effect G b h h z (window (intensity d L) i)
      (test (delta d L D 0) c i) L| ≤ B*|d| *K * ∫ p, major D p := by
  have hp : 0 < c i := by linarith only [h₀,hh]
  have he := Surface.window_compact (f := intensity d L) ((continuous_const.mul hl).rexp) i
  have hf := Surface.window_compact (trim_continuous (Surface.delta_continuous (d := d) hl hd)
    (c i)) i
  have hu : ∀ y, test (delta d L D 0) c i y ≠ 0 → 4*h ≤ ‖y - G.position 0‖ := by
    intro y hy
    rw [Frame.position_zero,sub_zero]
    exact hh.trans (test_support hr hp hy).1
  have hv : ∀ y, test (delta d L D 0) c i y ≠ 0 → 4*h ≤ ‖y - G.position z‖ := by
    intro y hy
    rw [norm_sub_rev]
    linarith only [norm_le_norm_sub_add (G.position z) y,hz,(test_support hr hp hy).2,hh,hc]
  rw [effect (g := test (delta d L D 0) c i) hρ hA he hf h₀ hu hv,← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hn : test (delta d L D 0) c i p = 0
  · have hb := (abs_nonneg _).trans (hB p)
    rw [hn,abs_zero,zero_mul]
    unfold major
    positivity
  exact (mul_le_mul (test_cost d L D c hB i p) (hk p hn) (abs_nonneg _)
    ((abs_nonneg _).trans (test_cost d L D c hB i p))).trans_eq (by unfold major; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
