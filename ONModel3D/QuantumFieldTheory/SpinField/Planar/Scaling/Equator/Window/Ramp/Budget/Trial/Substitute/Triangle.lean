module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal trial has four possible answers. Their affine
densities have a uniform upper bound, so their relative entropy controls
the sum of the squared coordinate increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

theorem triangle (c : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * c) = c / 2 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem small {p q : ℝ} (hp : p ∈ Icc (1 / 2) (3 / 2))
    (hq : q ∈ Icc (1 / 2) (3 / 2)) :
    (p - q) ^ 2 ≤ 4 * delta p q := by
  have hp' : 0 < p := by linarith [hp.1]
  have hq' : 0 < q := by linarith [hq.1]
  have hc : ContinuousOn (fun t => (1 - t) * curvature p q t) (Icc 0 1) := by
    unfold curvature
    refine (continuous_const.sub continuous_id).continuousOn.mul
      (continuousOn_const.div ?_ fun t ht => (blend_pos hp' hq' ht).ne')
    unfold blend
    fun_prop
  have hm : (∫ t in (0 : ℝ)..1, (1 - t) * ((p - q) ^ 2 / 2)) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * curvature p q t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hc.integrableOn_Icc)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
    apply div_le_div_of_nonneg_left (sq_nonneg _) (blend_pos hp' hq' ht)
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left hp.2 ht.1,
      mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr ht.2)]
  rw [triangle, delta_eq hp' hq'] at hm
  linarith only [hm]

/-- Relative entropy of the two answers, with the fair pair as reference. -/
def bitCost (u w : Fin 2 → ℝ) :=
  (∑ y, delta (Relay.law u y) (Relay.law w y)) / 4

theorem magnetic_lower {u w : Fin 2 → ℝ} (hu : ∀ i, |u i| ≤ 1 / 4)
    (hw : ∀ i, |w i| ≤ 1 / 4) :
    (∑ i, (u i - w i) ^ 2) ≤ 4 * bitCost u w := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    small (Relay.law_bound hu y) (Relay.law_bound hw y)
  have he : (∑ y, (Relay.law u y - Relay.law w y) ^ 2) =
      4 * ∑ i, (u i - w i) ^ 2 := by
    rw [Relay.sum_bit]
    simp [Relay.law, Fin.sum_univ_two, Relay.answer, Relay.sign]
    ring
  rw [he, ← Finset.mul_sum] at hs
  unfold bitCost
  linarith only [hs]

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {μ : Measure X} [IsFiniteMeasure μ] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {f g : X → ℝ} {p q : Z → ℝ} {A B : ℝ}

/-- A constant term in the Fisher comparison has half its coefficient
after integrating along the path. -/
theorem integrate (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x)
    (hp : Continuous p) (hq : Continuous q)
    (hp' : ∀ z, 0 < p z) (hq' : ∀ z, 0 < q z)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, fisher μ f g t ≤ A + B * fisher ρ p q t) :
    divergence μ f g ≤ A / 2 + B * divergence ρ p q := by
  have hi : IntervalIntegrable (fun t => (1 - t) * A) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj : IntervalIntegrable (fun t => B * ((1 - t) * fisher ρ p q t)) volume 0 1 :=
    (fisher_integrable hp hq hp' hq').const_mul _
  rw [← area hf hg hf' hg', ← area hp hq hp' hq', ← triangle A,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi hj]
  apply intervalIntegral.integral_mono_on zero_le_one (fisher_integrable hf hg hf' hg') (hi.add hj)
  intro t ht
  linarith only [mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.mpr ht.2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
