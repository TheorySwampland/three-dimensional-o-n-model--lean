module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Capture

/-! A finite set of directions and a common tolerance can be fixed
before choosing the aperture, the frequency and the error of the
stationary markers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter Recovery.Layer.Match
open Stress.Insertion.Radial (Good state)
open QFTInfra.Foundation (Config)
open scoped Topology Classical RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {μ : FieldLaw 2} {ψ : RealTest} {ε : ℝ} {n : ℕ} {x : Config 2 n}

def Resolves (S : Finset (band Q Δ)) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℝ (band Q Δ), (∀ x ∈ S, ∃ y ∈ U, ‖y-x‖ < ε) → U = ⊤

include s in
theorem finite (hp : Pack.Probe μ ψ) (e : Tag.Gain) :
    ∃ (S : Finset (band Q Δ)) (ε : ℝ), Resolves S ε ∧
      ∀ᶠ N in atTop, ∀ᶠ ξ in 𝓝[>] 0, ∀ᶠ τ in 𝓝[>] 0,
        ∀ w ∈ S, Uniform Q Δ ψ e N ξ τ ε w := by
  let := s.finite 3
  obtain ⟨S,hS,δ,hd,hδ⟩ := Span.robust _ (Span.direction s)
  have hu (w) (hw : w ∈ S) :
      ∀ᶠ N in atTop, ∀ᶠ ξ in 𝓝[>] 0, ∀ᶠ τ in 𝓝[>] 0,
        Uniform Q Δ ψ e N ξ τ δ w := by
    obtain ⟨n,l,x,hx,hs,rfl⟩ := hS hw
    exact capture s hp e l hx hs hd
  refine ⟨S,δ,hδ,?_⟩
  filter_upwards [(eventually_all_finset S).mpr hu] with N hN
  filter_upwards [(eventually_all_finset S).mpr hN] with ξ hξ
  exact (eventually_all_finset S).mpr hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
