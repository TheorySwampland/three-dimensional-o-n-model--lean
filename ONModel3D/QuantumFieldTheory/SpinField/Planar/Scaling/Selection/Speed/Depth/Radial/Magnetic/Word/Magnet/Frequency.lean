module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate

/-! Select a sufficiently small marker frequency before constructing the alphabet. The gain and the allowance are uniform over all subsequent coarse sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Recovery.Letter
open Selection.Observation.Estimate
open Equator.Window.Ramp.Budget.Plan.Scale (State leg Growth)
open scoped Classical

def Correct (ν : State) (ψ : RealTest) (e : Tag.Gain) (ξ τ : ℝ) : Prop :=
  ∃ α C U a : ℝ, Growth ν α C ∧ 0 < U ∧ 0 < a ∧
    ∀ {A : Type} [Fintype A] {l : ℕ} (P : Sensor (A × Tag.Bits) 0 l),
      1 ≤ l → Chain.Admissible ν ψ e ξ τ P →
      ∃ b, a ≤ b * leg ν l ∧
        ∀ s, l ≤ s → Single.Fit ν α (Tag.average P) l s b U

def Frequency (ν : State) (ψ : RealTest) (e : Tag.Gain) (ξ : ℝ) : Prop :=
  ∃ u > (0:ℝ), Correct ν ψ e ξ u

variable {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ u : ℝ}

theorem Correct.mono (h : Correct ν ψ e ξ u) (ht : τ ≤ u) :
    Correct ν ψ e ξ τ := by
  obtain ⟨α,C,U,a,g,hU,ha,h⟩ := h
  exact ⟨α,C,U,a,g,hU,ha,fun P hl hp => h P hl ⟨hp.1,hp.2.1,hp.2.2.trans ht⟩⟩

theorem frequency (hν : IsFreeBoundaryState betaChi ν)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (e : Tag.Gain) :
    ∃ z > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) z, Frequency ν ψ e ξ := by
  obtain ⟨K,A,B,α,C,r,g⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨U,hU,hu⟩ := Single.prediction_bound g
  obtain ⟨z,hz,h⟩ := Chain.marker_charge r g hu h₀ hn e.pos
  refine ⟨z,hz,fun ξ hξ => ?_⟩
  obtain ⟨δ,a,hδ,ha,hm⟩ := h ξ hξ
  refine ⟨δ,hδ,α,C,U,a,g,hU,ha,?_⟩
  intro A _ l P hl hp
  exact hm l l hl le_rfl (by omega) _ hp.1.vector hp.1.marker.bound hp.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
