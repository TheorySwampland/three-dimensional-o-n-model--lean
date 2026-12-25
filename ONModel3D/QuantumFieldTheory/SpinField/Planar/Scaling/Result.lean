module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Classify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transfer

/-! Consequences of nonzero full-mesh weak convergence at the free XY
susceptibility threshold, with all tests in one probe unit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom
open scoped Topology

/-- If any positive unit gives nonzero weak convergence on the full mesh,
then the probe limit scales and has an interacting joint reconstruction.
Every other nonzero weak limit is classified on its original sequence. -/
theorem scaling_of_full_limit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest) (hp : p ≠ 0)
    (hfull : HasFullLimit ν S) :
    ∃ (μ : FieldLaw 2) (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)) (Δ : ℝ),
      HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ ∧ IsNondegenerate μ ∧
      (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1 ∧
      1 / 2 < Δ ∧ Δ ≤ 3 / 4 ∧ Scales μ Δ ∧
      (∀ r : Spacing, Tendsto (fun a : Spacing =>
        probeNorm ν S p ⟨r.val * a.val, mul_pos r.property a.property⟩ / probeNorm ν S p a)
        atBot (𝓝 (r.val ^ Δ))) ∧
      HasNonGaussianMarginal μ ∧ FullDeficit ν S p μ ∧ Reconstructs μ M W ∧
      HasNonzeroTwoPoint (N := 2) W ∧ HasNonzeroTruncatedFourPoint W ∧
      ClassifiesUnits ν S p μ W := by
  obtain ⟨μ, hl, hn, hv⟩ := full_probe_limit hν hS hp hfull
  have hb := probe_pos hν hS hp
  obtain ⟨Δ, hscale, hr⟩ :=
    scales_of_probe_limit hS hp hb (continuous_probeNorm ν hS p) hl hn
  obtain ⟨hd, hd'⟩ := exponent_bounds hν (frequently_lower hν) (probe_comparable hν hS hp) hr
  obtain ⟨M, W, hng, hdef, hrec, h₂, h₄⟩ := transfer hν hS hp hl hn hv
  exact ⟨μ, M, W, Δ, hl, hn, hv, hd, hd', hscale, hr, hng, hdef, hrec, h₂, h₄,
    classify hS hb hl hv hrec⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
