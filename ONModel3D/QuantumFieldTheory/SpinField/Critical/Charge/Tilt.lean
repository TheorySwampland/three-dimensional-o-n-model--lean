module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Gap
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A continuous weight and a pair of sources on a compact space.
Differentiate in the complex parameter on the closed unit disk, then
restrict to the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → ℝ} {P Q : Ω → ℂ}

def tilt (μ : Measure Ω) (W : Ω → ℝ) (P Q : Ω → ℂ) (t : ℝ) : ℝ :=
  (∫ ω, (W ω : ℂ) * Complex.exp ((t : ℂ) * P ω + conj (Q ω)) ∂μ).re

theorem tilt_deriv (μ : Measure Ω) [IsFiniteMeasure μ] (hw : Continuous W)
    (hp : Continuous P) (hq : Continuous Q) :
    HasDerivAt (tilt μ W P Q)
      (∫ ω, ((W ω : ℂ) * P ω) * Complex.exp (conj (Q ω)) ∂μ).re 0 := by
  let F := fun t : ℂ => fun ω => (W ω : ℂ) * Complex.exp (t * P ω + conj (Q ω))
  let D := fun t : ℂ => fun ω => F t ω * P ω
  have hF (t : ℂ) : Continuous (F t) := by unfold F; fun_prop
  have hD : Continuous (fun p : ℂ × Ω => D p.1 p.2) := by unfold D F; fun_prop
  have hd (t : ℂ) (ω : Ω) : HasDerivAt (fun u => F u ω) (D t ω) t := by
    have h := ((((hasDerivAt_id' t).mul_const (P ω)).add_const (conj (Q ω))).cexp).const_mul
      (W ω : ℂ)
    simpa only [one_mul,D,F,mul_assoc] using h
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_univ (X := Ω))).exists_bound_of_continuousOn hD.continuousOn
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := D) (bound := fun _ => C) (x₀ := (0 : ℂ))
    (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 1 from one_pos))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hF 0).mul hp).aestronglyMeasurable
    (Eventually.of_forall fun ω t ht => hC (t,ω) ⟨ht,Set.mem_univ _⟩) (integrable_const _)
    (Eventually.of_forall fun ω t _ => hd t ω)
  have he (ω : Ω) : D 0 ω = ((W ω : ℂ) * P ω) * Complex.exp (conj (Q ω)) := by
    simp [D,F,mul_right_comm]
  have h := hi.2
  simp_rw [he] at h
  apply HasDerivAt.real_of_complex (e := fun t => ∫ ω, F t ω ∂μ)
  simpa only [Complex.ofReal_zero] using h

structure Rotating (μ : Measure Ω) (turn : Circle → Ω → Ω)
    (W : Ω → ℝ) (P Q : Ω → ℂ) : Prop where
  preserving : ∀ a, MeasurePreserving (turn a) μ μ
  weight : Continuous W
  first : Continuous P
  second : Continuous Q
  invariant : ∀ a ω, W (turn a ω) = W ω
  positive : ∀ a ω, P (turn a ω) = (a : ℂ) * P ω
  negative : ∀ a ω, Q (turn a ω) = (a : ℂ) * Q ω

variable {turn : Circle → Ω → Ω}

theorem Rotating.origin (h : Rotating μ turn W P Q) : tilt μ W P Q 0 = ∫ ω, W ω ∂μ := by
  have he := integral_selected 0 h.preserving
    (X := fun ω => (W ω : ℂ)) (Y := fun ω => conj (Q ω))
    (Complex.continuous_ofReal.comp h.weight) h.second.star
    (by intros; simp [h.invariant]) (by intros; simp [h.negative])
  simp only [tilt,Complex.ofReal_zero,zero_mul,zero_add,he,pow_zero,mul_one,
    Nat.factorial_zero,Nat.cast_one,div_one,integral_complex_ofReal,Complex.ofReal_re]

omit [CompactSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem real_integral_eq {F : Ω → ℂ} (hi : Integrable F μ) :
    (∫ ω, F ω ∂μ).re = ∫ ω, (F ω).re ∂μ := (integral_re hi).symm

theorem Rotating.derivative (h : Rotating μ turn W P Q) :
    HasDerivAt (tilt μ W P Q) (∫ ω, (P ω * conj (Q ω)).re * W ω ∂μ) 0 := by
  have hc : Continuous (fun ω => (W ω : ℂ) * P ω) :=
    (Complex.continuous_ofReal.comp h.weight).mul h.first
  have he := integral_selected 1 h.preserving
    (X := fun ω => (W ω : ℂ) * P ω) (Y := fun ω => conj (Q ω)) hc h.second.star
    (by intros; simp [h.invariant,h.positive,mul_left_comm]) (by intros; simp [h.negative])
  have hd := tilt_deriv μ h.weight h.first h.second
  simp only [he,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at hd
  have hi : Integrable (fun ω => ((W ω : ℂ) * P ω) * conj (Q ω)) μ :=
    (hc.mul h.second.star).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [real_integral_eq hi] at hd
  simpa only [mul_assoc,Complex.re_ofReal_mul,mul_comm (W _)] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
