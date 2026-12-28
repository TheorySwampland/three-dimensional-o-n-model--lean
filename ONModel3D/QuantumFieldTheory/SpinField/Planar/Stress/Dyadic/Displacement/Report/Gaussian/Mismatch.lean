module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Flow.Continuation

/-!
# Testing the difference of two noisy signals
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

variable {f g : Table I → ℝ} {M N : ℝ}

theorem smooth_test (hf : Test f M) : Test (smooth f) M := by
  have hm : Measurable (fun p : Table I × Table I => f (p.2+p.1)) :=
    hf.1.comp (measurable_snd.add measurable_fst)
  exact ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := law I)).measurable,
    fun x => (hf.comp (measurable_id.add (measurable_const (a := x)))).mean (law I)⟩

theorem smooth_sub (hf : Test f M) (hg : Test g N) (x : Table I) :
    smooth (f-g) x = smooth f x - smooth g x :=
  integral_sub ((hf.comp (measurable_id.add (measurable_const (a := x)))).integrable (law I))
    ((hg.comp (measurable_id.add (measurable_const (a := x)))).integrable (law I))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I}

/-- Absolute size of a noise-averaged test under the source law. -/
def size (μ : Measure Ω) (S : Ω → Table I) (f : Table I → ℝ) :=
  ∫ σ, |smooth f (S σ)| ∂μ

def cost (μ : Measure Ω) (S : Ω → Table I) (C H : ℝ) :=
  Flow.Growth (law I) (size μ S) C H

/-- Uniformity over q is outside the integral. This bounds every
bounded source paired with the smoothed discrepancy. -/
def mismatch (μ : Measure Ω) (S U : Ω → Table I) (f : Table I → ℝ) :=
  ∫ σ, |smooth f (S σ) - smooth f (U σ)| ∂μ

def Fit (μ : Measure Ω) (S U : Ω → Table I) (d : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ f, Test f B → mismatch μ S U f ≤ d * B

theorem integrable_test (hS : Measurable S) (hf : Test f M) :
    Integrable (fun σ => smooth f (S σ)) μ :=
  ((smooth_test hf).comp hS).integrable μ

theorem integrable_gap (hS : Measurable S) (hU : Measurable U) (hf : Test f M) :
    Integrable (fun σ => |smooth f (S σ)-smooth f (U σ)|) μ :=
  ((integrable_test hS hf).sub (integrable_test hU hf)).abs

theorem triangle (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Measurable S)
    (hU : Measurable U) : Flow.Triangle (mismatch μ S U) := by
  intro A B f g hf hg
  have hi := integrable_gap (μ := μ) hS hU hg
  have hj := integrable_gap (μ := μ) hS hU (Flow.difference hf hg)
  unfold mismatch
  rw [← integral_add hi hj]
  refine integral_mono (integrable_gap hS hU hf) (hi.fun_add hj) fun σ => ?_
  rw [smooth_sub hf hg, smooth_sub hf hg]
  have he : smooth f (S σ) - smooth f (U σ) =
      (smooth g (S σ) - smooth g (U σ)) +
      (smooth f (S σ)-smooth g (S σ) - (smooth f (U σ)-smooth g (U σ))) := by ring
  rw [he]
  exact abs_add_le _ _

theorem mismatch_le (hS : Measurable S) (hU : Measurable U) (hf : Test f M) :
    mismatch μ S U f ≤ size μ S f + size μ U f := by
  have hi := (integrable_test (μ := μ) hS hf).abs
  have hj := (integrable_test (μ := μ) hU hf).abs
  unfold size
  rw [← integral_add hi hj]
  exact integral_mono (integrable_gap hS hU hf) (hi.fun_add hj) (fun _ => abs_sub _ _)

omit [IsProbabilityMeasure μ] in
theorem at_time (ht : 0 ≤ t) (d : ℝ) :
    Flow.Bound (evolution I) (mismatch μ S U) t d ↔
      Fit μ (fun σ => gain t • S σ) (fun σ => gain t • U σ) d := by
  have he (B : ℝ) (q : Table I → ℝ) (hq : Test q B) :
      mismatch μ S U ((evolution I).act t q) =
      mismatch μ (fun σ => gain t • S σ) (fun σ => gain t • U σ) q := by
    unfold mismatch
    simp only [attenuation ht hq]
  exact ⟨fun h B hB q hq => (he B q hq).symm.trans_le (h B hB q hq),
    fun h B hB q hq => (he B q hq).trans_le (h B hB q hq)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
