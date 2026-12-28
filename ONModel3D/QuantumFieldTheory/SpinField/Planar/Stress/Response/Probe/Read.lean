module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Sample

/-! Removing a position variable of a probe after noise averaging.
The zeroth and first derivatives both recover the previously defined
smoothed lattice signals. This identity holds on each spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


variable {g f : RealTest} {h : ℝ}

theorem integrate_sample (z : Spacing → Spacing) (b : Spacing)
    (hg : HasCompactSupport ⇑g) (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    (∫ y, sample z b g y σ * f y) = ∑' a : Site, b.val ^ 3 *
      ((∫ y, g (position b a - y) * f y) * ((z b).val * (σ a).val 0)) := by
  obtain ⟨s, hs⟩ := exists_sites b hg hf.isCompact
  let X (a : Site) := (z b).val * (σ a).val 0
  let F (a : Site) (y : Point 2) := g (position b a - y) * f y
  have hz (a : Site) (ha : a ∉ s) (y : Point 2) : F a y = 0 := by
    by_cases hy : f y = 0
    · simp only [F, hy, mul_zero]
    · exact mul_eq_zero_of_left (hs a ha y (subset_tsupport _ hy)) _
  have hi (a : Site) : Integrable (F a) :=
    integrable_weight f.continuous hf fun y _ =>
      g.continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have he (y : Point 2) : sample z b g y σ * f y =
      ∑ a ∈ s, b.val ^ 3 * (F a y * X a) := by
    by_cases hy : f y = 0
    · simp [F, hy]
    rw [sample_eq z b s y (fun a ha => hs a ha y (subset_tsupport _ hy)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold F X
    ring
  simp_rw [he]
  rw [integral_finsetSum s (fun a _ => ((hi a).mul_const (X a)).const_mul (b.val ^ 3)),
    tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_mul_const]
  · intro a ha
    change b.val ^ 3 * ((∫ y, F a y) * X a) = 0
    simp only [hz a ha, integral_zero, zero_mul, mul_zero]

def signal (z : Spacing → Spacing) (b : Spacing) (h : ℝ) :
    Point 2 → Observable := sample z b (profile b h)

def speed (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (i : Fin 3) (y : Point 2) : Observable :=
  -sample z b (axisDerivative i (profile b h)) y

theorem integrate_signal (z : Spacing → Spacing) (b : Spacing) (hh : 0 < h)
    (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    (∫ y, signal z b h y σ * f y) = Smoothing.read z b f hf h σ := by
  rw [signal, integrate_sample z b (compact_profile _ _) hf]
  simp_rw [integrate_profile b hh hf]
  rfl

theorem integrate_speed (z : Spacing → Spacing) (b : Spacing) (hh : 0 < h)
    (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) (i : Fin 3) :
    (∫ y, speed z b h i y σ * f y) =
      -Smoothing.read z b (axisDerivative i f) (compact_axisDerivative i hf) h σ := by
  simp only [speed, Pi.neg_apply, neg_mul, integral_neg]
  rw [integrate_sample z b (compact_axisDerivative i (compact_profile _ _)) hf]
  simp_rw [integrate_axis b hh hf]
  rfl

theorem continuous_signal (z : Spacing → Spacing) (b : Spacing) (h : ℝ) :
    Continuous (signal z b h).uncurry :=
  sample_continuous z b (compact_profile _ _)

theorem continuous_speed (z : Spacing → Spacing) (b : Spacing) (h : ℝ) (i : Fin 3) :
    Continuous (speed z b h i).uncurry :=
  (sample_continuous z b (compact_axisDerivative i (compact_profile _ _))).neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
