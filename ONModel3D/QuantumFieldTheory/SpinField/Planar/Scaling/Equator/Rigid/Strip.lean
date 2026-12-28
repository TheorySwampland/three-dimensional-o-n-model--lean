module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Integrated

/-! Use one fixed frequency window on the cluster space. The jump
measure is explicit. For each dilation one needs the disk comparison,
a common lower bound, and the fixed-angle tests for real polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Critical Collision Filter MeasureTheory NonGaussian Set Orbit
open scoped Topology ContDiff

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {η : ℝ}
    {σ : Measure ℝ} {w : ℝ → ℝ} {δ : FieldLaw 2 → ℝ}

/-- The quantities K, E and Y are common to all observing bands. -/
def Bounds (σ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ s, ∃ (K : ℝ → ℝ → ℝ) (E Y : ℝ),
    (∀ᶠ a in atTop, Smearing (fun u => K a (u - a)) (a + Y) E) ∧
    Floor (deviation K E (square σ w s) Y) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tests (deviation K E (square σ w s) Y) (profile σ w) (posterior σ w ψ) s

theorem Bounds.comparison (h : Bounds σ w) (hs : Spectrum σ w) (hd : Density (profile σ w)) :
    Comparison law σ w := by
  intro s
  obtain ⟨K, E, Y, hu, hf, ht⟩ := h s
  refine ⟨K, E, Y, hu, fun ψ hψ hk => ?_⟩
  exact (ht ψ hψ hk).trial (posterior_band hs hψ.continuous hk) hd
    (upper_test (hs.square_pos s) hu) hf

theorem experiment (hw : SmoothWindow w) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, Bounds (axialSpectrum P) w) :
    Experiment ν S p law w δ :=
  hw.experiment hg hν hS hp moment fun P hP =>
    (ha P hP).comparison (hw.spectrum hg hν hS hp hP.1) (hw.density hg hν hS hp hP.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
