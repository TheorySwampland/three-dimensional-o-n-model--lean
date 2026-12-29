module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Resolution

/-! At every conformal cluster one stationary alphabet computes
the full invariant marginal basis and carries its signed formal
law at every order. The same initial frequency and tolerance
work at all sufficiently large odd widths. -/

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

open NonGaussian (betaChi)
open Recovery.Letter.Restart.Symmetry (Group3 bits Invariant)
open Uniqueness.Rank.Radial.Wall.Read (gain)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ) :
    ∃ (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (ρ : Group3 →* Equiv.Perm A) (c : Spacing) (ψ : RealTest)
      (e : Tag.Gain) (ξ τ : ℝ),
      Pack.Probe (Q.map fun ω => c.val • ω) ψ ∧ Invariant ψ ∧ 0 < ξ ∧ 0 < τ ∧
      ∀ᶠ m : ℕ in atTop, ∃ v : Model Q Δ m (A × Tag.Bits),
        v.U.letter = bits ρ ∧ Marked Q v.W ψ e.val (ξ*(c.val/gain Q)) τ ∧
        Inner v ∧ Outer v ∧ ∃ r, Nonempty (Setup v r) := by
  obtain ⟨A,fa,ma,sa,na,ρ,c,ψ,e,B,hψ,hs,hB,h⟩ := construction hν hS hp hQ s
  obtain ⟨ξ,τ,hξ,hb,hτ,hu⟩ := resolution s hψ e hB (div_pos c.property s.positive)
  refine ⟨A,fa,ma,sa,na,ρ,c,ψ,e,ξ,τ,hψ,hs,hξ,hτ,?_⟩
  filter_upwards [h ξ hξ hb τ hτ] with m hm
  obtain ⟨v,ha,hw⟩ := hm
  obtain ⟨hi,he⟩ := hu v hw
  exact ⟨v,ha,hw,hi,he,setup hν hS hp hQ hi he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
