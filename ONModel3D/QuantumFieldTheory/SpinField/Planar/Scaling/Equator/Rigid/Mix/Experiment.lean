module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Physical

/-! The axis experiment from a four-window test on the physical
diamonds. No polynomial data or weighted trajectories appear in the
input. A single coarse estimate handles all angles simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Critical Collision Filter Set MeasureTheory NonGaussian Orbit
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : ℝ → ℝ → ClosedSubmodule ℝ H} {ξ : ℝ → H} {E N Y s M : ℝ} {F P : ℝ → ℝ}

def Frames (A : ℝ → ℝ → ClosedSubmodule ℝ H) (ξ : ℝ → H) (E N Y : ℝ)
    (F P : ℝ → ℝ) (s M : ℝ) :=
  ∀ c ∈ Ioo (0 : ℝ) 1, ∀ δ > (0 : ℝ), ∀ᶠ a in atTop,
    Nonempty (Frame (A a (tip Y a c)) (ξ a) N (leading E Y a c) F P s c M δ)

theorem Frames.vector (h : Frames A ξ E N Y F P s M) (hn : 0 < N) :
    VectorTests A ξ E N Y F P s M := by
  intro c hc t b p q v hq hv ε he
  let a : Param := ⟨b, t, p, q, v, hq, hv⟩
  obtain ⟨δ, hd, ht⟩ := a.trial (H := H) (F := F) (P := P) (s := s) (c := c) (M := M) hn he
  filter_upwards [h c hc δ hd] with u hu
  exact hu.elim (ht _ _ _)

variable [CompleteSpace H] {σ : Measure ℝ} {w : ℝ → ℝ}

def Windows (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ s, ∃ (N : ℝ → Network H) (ξ : ℝ → H) (E Y : ℝ),
    (∀ᶠ a in atTop, Chart (N a) ∧ Approximants (N a) (ξ a) (a+Y) E) ∧
    UniformBase (diamond N) ξ E (square σ w s) Y ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ M : ℝ, (∀ x, |posterior σ w ψ x| ≤ M) ∧
        Frames (diamond N) ξ E (square σ w s) Y (profile σ w) (posterior σ w ψ) s M

theorem Windows.physical (h : Windows H σ w) (hs : Spectrum σ w) : Physical H σ w := by
  intro s
  obtain ⟨N, ξ, E, Y, hu, hf, ht⟩ := h s
  refine ⟨N, ξ, E, Y, hu, hf.common (hs.square_pos s), ?_⟩
  intro ψ hψ hk
  obtain ⟨M, hm, hv⟩ := ht ψ hψ hk
  exact ⟨M, hm, hv.vector (hs.square_pos s)⟩

variable {ν : State} {S : LatticeFamily} {p : RealTest} {η : ℝ} {δ : FieldLaw 2 → ℝ}

theorem windows_experiment (hw : SmoothWindow w) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : ∀ Q ∈ equality (clusterLaws ν S p) (timeAct p) δ, Windows H (axialSpectrum Q) w) :
    Experiment ν S p law w δ :=
  physical_experiment hw hg hν hS hp fun Q hQ =>
    (h Q hQ).physical (hw.spectrum hg hν hS hp hQ.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
