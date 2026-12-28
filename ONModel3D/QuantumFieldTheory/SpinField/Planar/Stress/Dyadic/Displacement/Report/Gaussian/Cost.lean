module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Frame

/-!
# Uniform transfer to larger signal strength for finite-rank projections
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {J : Type} [Fintype J] {C H ε δ : ℝ} {f : Table I → ℝ} {M : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I}

namespace Frame

variable (A : Frame I J)

def project (S : Ω → Table I) (σ : Ω) : Table I := A.proj *ᵥ S σ

theorem measurable_project (hS : Measurable S) : Measurable (A.project S) :=
  (measurable_matrix A.proj).comp hS

omit [IsProbabilityMeasure μ] in
theorem cost_project (h : cost μ S C H) : cost μ (A.project S) C H := by
  classical
  intro n B b hB hb f hf he
  have hh := h n hB hb _ (A.lifted_test hf) ((A.lifted_contract hf).trans he)
  simpa only [size,A.lifted_value hf,project] using hh

theorem cost_mismatch (hS : Measurable S) (h : cost μ S C H) :
    Flow.Growth (law I) (mismatch μ S (A.project S)) (2*C) H := by
  intro n B b hB hb f hf he
  refine (mismatch_le hS (A.measurable_project hS) hf).trans ?_
  rw [mul_assoc,two_mul]
  exact add_le_add (h n hB hb f hf he) (A.cost_project h n hB hb f hf he)

end Frame

/-- Constants work simultaneously for all finite tables and all
orthogonal compressions. The low-precision threshold is chosen before
the frame. -/
theorem propagate (hC : 0 < C) (hH : 0 < H)
    (ht : 0 < t) (hu : 0 ≤ u) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {I J : Type} [Fintype I] [Fintype J] {Ω : Type}
      [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Table I}
      (A : Frame I J), Measurable S → cost μ S C H →
      Fit μ (fun σ => gain u • S σ) (fun σ => gain u • A.project S σ) d →
      Fit μ (fun σ => gain t • S σ) (fun σ => gain t • A.project S σ) ε := by
  obtain ⟨d,hd,h⟩ := Flow.propagation (show 0 < 2*C by positivity) hH ht hu he
  refine ⟨d,hd,?_⟩
  intro I J _ _ Ω _ μ _ S A hS hcost hfit
  exact (at_time ht.le ε).mp
    (h (evolution I) (triangle μ hS (A.measurable_project hS)) (A.cost_mismatch hS hcost)
      ((at_time hu d).mpr hfit))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
