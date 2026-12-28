module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Region

/-! Combine the far tail and the diagonal core at reciprocal physical
radii. No envelope is required for the common insertion coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory Filter
open Observation.Lattice (value)
open Contact (away away_eq portion width width_bounds regular_ratio)
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ξ τ δ B : ℝ}

private theorem combine {x y z c d u v w : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : u ≤ w) (hv : v ≤ w) (h : |x - y| ≤ c * u) (k : |z| ≤ d * v) :
    |x - (y - z)| ≤ (c + d) * w := by
  rw [show x - (y - z) = x - y + z by abel, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hu hc))
    (k.trans (mul_le_mul_of_nonneg_left hv hd)))

theorem joint (hν : IsFreeBoundaryState betaChi ν) (p : RealTest)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      let a := spacing t
      let m := width ξ τ t
      let q := probe ξ τ t p
      let e := error ξ t ^ min τ (τ * δ)
      |value ν a (fun _ => 0) (fun _ : Fin 2 => p) -
        away ν a q m (spinMoment ν (fun _ => 0))| ≤ C * e ∧
      |transported ν a (fun _ => 0) (fun _ : Fin 2 => p) -
        away ν a q m (velocity ν (fun _ => 0))| ≤ C * e := by
  obtain ⟨D, hD, hd⟩ := contact_bound p hν
  obtain ⟨K, hK, hk⟩ := reference_error p hν
  let A := D * (B * (3 : ℝ) ^ δ)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨K + A, add_nonneg hK hA, ?_⟩
  filter_upwards [regular_ratio hν hξ hξ₁ hτ hδ hB hr, width_bounds hξ hξ₁ hτ,
    eventually_ge_atTop (0 : ℝ)] with t ht hw ht'
  let q := probe ξ τ t p
  let a := spacing t
  let m := width ξ τ t
  have ha : a.val ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht')
  have hu := Real.rpow_le_rpow_of_exponent_ge (Speed.error_pos ξ t)
    (Speed.error_le_one ht' ξ) (min_le_left τ (τ * δ))
  have hv := Real.rpow_le_rpow_of_exponent_ge (Speed.error_pos ξ t)
    (Speed.error_le_one ht' ξ) (min_le_right τ (τ * δ))
  have he := hd (scale ξ τ t) (scale_le hτ ht') m a hw.1 hw.2.1
  have hf := hk a (scale ξ τ t) ha
  have hg : D * (boxSum ν (2 * m + 1) / boxSum ν (meshRadius a)) ≤
      A * error ξ t ^ (τ * δ) := by
    unfold A
    rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left ht hD
  dsimp only
  rw [away_eq a q m (spinMoment ν (fun _ => 0)) (summable_term (fun _ => 0) (fun _ => q) ν a),
    away_eq a q m (velocity ν (fun _ => 0))
      (hasSum_velocity (fun _ => 0) (fun _ => q) a hν).summable]
  exact ⟨combine hK hA hu hv hf.1 (he.1.trans hg), combine hK hA hu hv hf.2 (he.2.trans hg)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
