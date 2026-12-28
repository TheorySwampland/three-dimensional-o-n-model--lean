module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Physical
import Mathlib.Tactic.Ring

/-! Use a single physical diamond for the upper comparison and the
lower trials. The ambient vector and network may depend on the past
tip, while the energy, frequency scale and future offset stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Critical Collision Filter MeasureTheory NonGaussian Orbit
open UniqueCFT.Geometry.Sector (cone)
open UniqueCFT.Geometry.Cone (vertical)
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Measure ℝ} {w : ℝ → ℝ}

def diamond (N : ℝ → Network H) (a b : ℝ) := N a (cone (vertical (a+b)))

def Approximants (N : Network H) (ξ : H) (T E : ℝ) : Prop :=
  ∃ (y : ℕ → H) (e : ℕ → ℝ), (∀ j, Constants N (y j)) ∧
    (∀ j, Supports N (y j) T (e j)) ∧ Tendsto y atTop (𝓝 ξ) ∧ Tendsto e atTop (𝓝 E)

def Physical (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ s, ∃ (N : ℝ → Network H) (ξ : ℝ → H) (E Y : ℝ),
    (∀ᶠ a in atTop, Chart (N a) ∧ Approximants (N a) (ξ a) (a+Y) E) ∧
    Common (diamond N) ξ E (square σ w s) Y ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ M : ℝ, (∀ x, |posterior σ w ψ x| ≤ M) ∧
        VectorTests (diamond N) ξ E (square σ w s) Y (profile σ w) (posterior σ w ψ) s M

theorem Physical.bounds (h : Physical H σ w) (hs : Spectrum σ w)
    (hd : Density (profile σ w)) (h₂ : ContDiff ℝ 2 (profile σ w)) : Bounds σ w := by
  intro s
  obtain ⟨N, ξ, E, Y, hu, hf, ht⟩ := h s
  refine ⟨reading (diamond N) ξ, E, Y, ?_, hf.floor (hs.square_pos s), ?_⟩
  · filter_upwards [hu] with a ha
    obtain ⟨hc, y, e, hy, hz, hx, he⟩ := ha
    have heq : (fun u => reading (diamond N) ξ a (u-a)) = verticalForm (N a) (ξ a) := by
      funext u
      simp only [reading, diamond, verticalForm, Rigid.height, show a+(u-a)=u by ring]
    rw [heq]
    exact hc.physical hy hz hx he
  intro ψ hψ hk
  obtain ⟨_, hM, hv⟩ := ht ψ hψ hk
  exact hv.tests (hs.square_pos s) hd h₂ (posterior_band hs hψ.continuous hk) hM

variable {ν : State} {S : LatticeFamily} {p : RealTest} {η : ℝ} {δ : FieldLaw 2 → ℝ}

theorem physical_experiment (hw : SmoothWindow w) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : ∀ Q ∈ equality (clusterLaws ν S p) (timeAct p) δ, Physical H (axialSpectrum Q) w) :
    Experiment ν S p law w δ :=
  experiment hw hg hν hS hp fun Q hQ =>
    (h Q hQ).bounds (hw.spectrum hg hν hS hp hQ.1)
      (hw.density hg hν hS hp hQ.1) (hw.profile_smooth hg hν hS hp hQ.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
