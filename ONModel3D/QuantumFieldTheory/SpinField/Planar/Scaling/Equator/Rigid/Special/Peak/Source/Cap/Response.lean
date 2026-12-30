module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Guard
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-! Differentiate a genuine source profile in any real logarithmic
direction. Joint differentiability on a two-dimensional plane suffices
for subtracting the compactly supported variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff

def profile (F : PairField) (d T : ℝ) (z : Point 2) (b : Point 2 → ℝ) (t : ℝ) :=
  F z (fun q => T * exp (-d * (t * b q)))

def slope (F : PairField) (d T : ℝ) (z : Point 2) (b : Point 2 → ℝ) :=
  deriv (profile F d T z b) 0

def surface (F : PairField) (d T : ℝ) (z : Point 2) (b c : Point 2 → ℝ)
    (v : ℝ × ℝ) := F z (fun q => T * exp (-d * (v.1 * b q + v.2 * c q)))

def localized (n ρ : ℝ) (z q : Point 2) := window n q * direction ρ z q

theorem localized_smooth (n : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Point 2) :
    ContDiff ℝ ∞ (localized n ρ z) :=
  (window_smooth n).mul (direction_smooth hρ z)

theorem localized_compact (n ρ : ℝ) (z : Point 2) : HasCompactSupport (localized n ρ z) :=
  (window_compact n).mul_right (f' := direction ρ z)

theorem localized_center (n ρ : ℝ) (z : Point 2) :
    localized n ρ z =ᶠ[𝓝 (0 : Point 2)] 0 := by
  filter_upwards [window_center n] with q hq
  simp only [localized, hq, Pi.zero_apply, zero_mul]

theorem slope_direction (F : PairField) (d T ρ : ℝ) (z : Point 2) :
    slope F d T z (direction ρ z) = exchanged F d T ρ z := by
  apply congrArg (fun f : ℝ → ℝ => deriv f 0)
  funext t
  unfold profile twisted twistSource direction
  simp only [mul_add]

variable {F : PairField} {d T : ℝ} {z : Point 2} {b c : Point 2 → ℝ}

private theorem line_derivative (h : DifferentiableAt ℝ (surface F d T z b c) 0)
    (v : ℝ × ℝ) :
    HasDerivAt (profile F d T z (v.1 • b + v.2 • c))
      (fderiv ℝ (surface F d T z b c) 0 v) 0 := by
  let f := surface F d T z b c
  have hd : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact h.hasFDerivAt
  have hv := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  rw [one_smul] at hv
  have he : f ∘ (fun t : ℝ => t • v) = profile F d T z (v.1 • b + v.2 • c) := by
    funext t
    refine congrArg (F z) (funext fun q => ?_)
    change T * exp (-d * (t * v.1 * b q + t * v.2 * c q)) =
      T * exp (-d * (t * (v.1 * b q + v.2 * c q)))
    rw [mul_add t, mul_assoc t v.1, mul_assoc t v.2]
  rw [← he]
  exact hv

theorem slope_sub (h : DifferentiableAt ℝ (surface F d T z b c) 0) :
    slope F d T z (b - c) = slope F d T z b - slope F d T z c := by
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  have h₁ := (line_derivative h u).deriv
  have h₂ := (line_derivative h v).deriv
  have h₃ := (line_derivative h (u - v)).deriv
  rw [map_sub, ← h₁, ← h₂] at h₃
  simpa [u, v, slope, sub_eq_add_neg] using h₃

theorem slope_measurable {b c : Point 2 → Point 2 → ℝ}
    (h : ∀ z ≠ 0, DifferentiableAt ℝ (surface F d T z (b z) (c z)) 0)
    (hm : ∀ t, Measurable (fun z => profile F d T z (c z) t)) :
    AEStronglyMeasurable (fun z => slope F d T z (c z)) volume := by
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
    (f := fun t z => t⁻¹ * (profile F d T z (c z) t - profile F d T z (c z) 0))
    (fun t => (measurable_const.mul ((hm t).sub (hm 0))).aestronglyMeasurable) ?_
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
  have hd := line_derivative (h z hz) (0, 1)
  simp only [zero_smul, one_smul, zero_add] at hd
  simpa only [zero_add, smul_eq_mul, slope, hd.deriv] using hd.tendsto_slope_zero_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
