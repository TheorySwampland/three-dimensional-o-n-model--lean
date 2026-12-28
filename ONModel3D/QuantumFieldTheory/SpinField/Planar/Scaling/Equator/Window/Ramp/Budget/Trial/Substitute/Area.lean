module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relative entropy along the segment of two positive window densities.
The primitive is obtained by integrating the rational curvature against
the triangular weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

/-- The first argument is the law at the end of the path. -/
def blend (p q t : ℝ) := q + t * (p - q)

/-- Compensated relative entropy of two density values. -/
def delta (p q : ℝ) := p * (Real.log p - Real.log q) - p + q

def curvature (p q t : ℝ) := (p - q) ^ 2 / blend p q t

variable {p q t : ℝ}

theorem blend_pos (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < blend p q t := by
  unfold blend
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hq
  linarith only [mul_pos h hp, mul_nonneg (sub_nonneg.mpr ht.2) hq.le]

private theorem primitive (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => p * Real.log (blend p q s) - blend p q s)
      ((1 - t) * curvature p q t) t := by
  have hd : HasDerivAt (blend p q) (p - q) t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (p - q)).const_add q
  have hn := (blend_pos hp hq ht).ne'
  convert ((hd.log hn).const_mul p).sub hd using 1
  unfold curvature
  field_simp
  unfold blend
  ring

/-- Taylor's integral remainder in a form preserving the actual
density in the denominator. -/
theorem delta_eq (hp : 0 < p) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..1, (1 - t) * curvature p q t) = delta p q := by
  have h : ContinuousOn (fun t => (1 - t) * curvature p q t) (Icc 0 1) := by
    unfold curvature
    refine (continuous_const.sub continuous_id).continuousOn.mul
      (continuousOn_const.div ?_ fun t ht => (blend_pos hp hq ht).ne')
    unfold blend
    fun_prop
  have hi : IntervalIntegrable (fun t => (1 - t) * curvature p q t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h.integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    primitive hp hq (by rwa [uIcc_of_le zero_le_one] at ht)) hi]
  rw [show blend p q 1 = p by unfold blend; ring, show blend p q 0 = q by simp [blend]]
  unfold delta
  ring

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ}

/-- Integrated second derivative along the mixture. -/
def fisher (μ : Measure X) (f g : X → ℝ) (t : ℝ) :=
  ∫ x, curvature (f x) (g x) t ∂μ

def divergence (μ : Measure X) (f g : X → ℝ) := ∫ x, delta (f x) (g x) ∂μ

private theorem product (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) :
    Integrable (Function.uncurry fun t x => (1 - t) * curvature (f x) (g x) t)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) := by
  rw [Measure.restrict_prod_eq_prod_univ, uIoc_of_le zero_le_one]
  apply IntegrableOn.mono_set _ (Set.prod_mono Ioc_subset_Icc_self (Set.Subset.refl _))
  apply ContinuousOn.integrableOn_compact' (isCompact_Icc.prod isCompact_univ)
    (measurableSet_Icc.prod MeasurableSet.univ)
  simp only [curvature]
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) ?_ ?_)
  · unfold blend
    fun_prop
  · intro tx h
    exact (blend_pos (hp _) (hq _) h.1).ne'

theorem fisher_integrable (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) :
    IntervalIntegrable (fun t => (1 - t) * fisher μ f g t) volume 0 1 := by
  rw [intervalIntegrable_iff, IntegrableOn]
  have h := (product (μ := μ) hf hg hp hq).integral_prod_left
  simpa only [fisher, Function.uncurry, integral_const_mul] using h

/-- Relative entropy between the two endpoints is the weighted integral
of the Fisher response. Positivity and continuity on the true windows
make the endpoint contributions finite. -/
theorem area (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) :
    (∫ t in (0 : ℝ)..1, (1 - t) * fisher μ f g t) = divergence μ f g := by
  unfold fisher divergence
  simp_rw [← integral_const_mul]
  rw [intervalIntegral_integral_swap (product hf hg hp hq)]
  exact integral_congr_ae (ae_of_all _ fun x => delta_eq (hp x) (hq x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
