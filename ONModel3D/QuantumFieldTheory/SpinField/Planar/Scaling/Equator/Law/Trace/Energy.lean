module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

/-! The comparison at equality orbits in terms of one positive-axis
energy density. Compactness of the magnetic cluster set supplies the
global bound required to construct an invariant spectral majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open MeasureTheory Set
open scoped SchwartzMap

namespace Trace

/-- Data for one orbit. Only one nonzero analytic window is needed. -/
structure AxisSpectrum (v : ℝ → ℝ) where
  d : ℝ → ℝ
  w : 𝓢(ℝ, ℝ)
  ξ : Measure ℝ
  monotone : Monotone d
  integrable : ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-(r * x))) (energy d)
  value : ∀ r : ℝ, 0 < r →
    (∫ x, Real.exp (-(r * x)) ∂energy d) = (r ^ 6)⁻¹ * v (Real.log r)
  analytic : AnalyticOnNhd ℝ w univ
  nonneg : ∀ x, 0 ≤ w x
  nonzero : w ≠ 0
  finite : Integrable (fun u => u ^ 2) ξ
  positive : 0 < ∫ u, u ^ 2 ∂ξ
  comparison : Comparison (energy d) ξ w

def AxisSpectrum.profile {v : ℝ → ℝ} (h : AxisSpectrum v)
    {B : ℝ} (hb : ∀ t, v t ≤ B) : Profile v :=
  .of_quintic (quintic_of_laplace h.monotone hb h.integrable h.value)
    h.value h.analytic h.nonneg h.nonzero h.finite h.positive h.comparison

end Trace

open Critical NonGaussian Orbit

theorem probe_equality_of_energy {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {m δ D A : FieldLaw 2 → ℝ} {r : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hc : ContinuousOn A (clusterLaws ν S p))
    (hz : ∀ P ∈ clusterLaws ν S p, A P = 0 ↔ ∀ t, timeAct p t P = P)
    (ht : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Trace.AxisSpectrum (fun t => A (timeAct p t P)))) :
    equality (clusterLaws ν S p) (timeAct p) δ = fixed (clusterLaws ν S p) (timeAct p) := by
  obtain ⟨B, hB⟩ := (clusterLaws_compact hν hS hp).bddAbove_image hc
  refine probe_equality hν hS hp hi hu a hc hz fun P hP => ?_
  obtain ⟨h⟩ := ht P hP
  exact ⟨h.profile (B := B) fun t => hB ⟨_, hi.invariant P hP.1 t, rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
end
