module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Pairing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Band

/-! From the physical chart, the single coarse window and the
entrywise limits of the four unweighted windows to the axis reading.
The bound on the posterior follows from compact support of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Critical Collision Filter Set MeasureTheory NonGaussian Orbit
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Measure ℝ} {w : ℝ → ℝ}

def Source (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ s, ∃ (N : ℝ → Network H) (ξ : ℝ → H) (E Y : ℝ),
    (∀ᶠ a in atTop, Chart (N a) ∧ Approximants (N a) (ξ a) (a+Y) E) ∧
    UniformBase (diamond N) ξ E (square σ w s) Y ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ c ∈ Ioo (0 : ℝ) 1, ∀ δ > (0 : ℝ), ∀ᶠ a in atTop,
        Nonempty (Pairing (diamond N a (tip Y a c)) (ξ a) σ w ψ (leading E Y a c) s c δ)

theorem Source.windows (h : Source H σ w) (hs : Spectrum σ w) : Windows H σ w := by
  intro s
  obtain ⟨N, ξ, E, Y, hu, hf, ht⟩ := h s
  refine ⟨N, ξ, E, Y, hu, hf, ?_⟩
  intro ψ hψ hk
  obtain ⟨M, _, hm⟩ := compact_bound hψ.continuous hk
  refine ⟨M, moment_bound hs hm, ?_⟩
  intro c hc δ hd
  filter_upwards [ht ψ hψ hk c hc δ hd] with a ha
  exact ha.map fun v => v.frame hs hψ.continuous hm

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {η r : ℝ} {δ m : FieldLaw 2 → ℝ}

theorem experiment (hw : SmoothWindow w) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : ∀ Q ∈ equality (clusterLaws ν S p) (timeAct p) δ, Source H (axialSpectrum Q) w) :
    Experiment ν S p law w δ :=
  windows_experiment hw hg hν hS hp fun Q hQ =>
    (h Q hQ).windows (hw.spectrum hg hν hS hp hQ.1)

theorem power_exists (hw : SmoothWindow w) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : ∀ Q ∈ equality (clusterLaws ν S p) (timeAct p) δ, Source H (axialSpectrum Q) w)
    (hr : 0 < r) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p)) :
    ∃ Q ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      let Δ := (3 - axialReading law w Q) / 2
      1/2 + η/2 ≤ Δ ∧ Δ ≤ 3/4 - η/2 ∧ 0 < line Q 1 ∧ Calibrated Q Δ :=
  (experiment hw hg hν hS hp h).power_exists hg hν hS hp hr hi hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
