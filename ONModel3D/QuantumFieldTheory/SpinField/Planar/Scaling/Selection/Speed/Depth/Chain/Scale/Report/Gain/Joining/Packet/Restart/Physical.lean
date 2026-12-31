module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet

/-! Use the exact normalized reader of a physical witness at the center of the real parameter neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology


namespace Restart

open Letter.Packet.Sensor (Approaches step)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter Recovery.Layer.Match
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {hν : IsFreeBoundaryState NonGaussian.betaChi ν} {hS : IsRawField S}
    {v : Model Q Δ m (A × Tag.Bits)}

theorem physical (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v) :
    let T := rebase Q c (reader h ψ ξ)
    Approaches (normalizedLaw Q) (fun n => (step Δ v.K)^[n] T) v.W ∧
    ∀ a > τ, Near (normalizedLaw Q) T a v.W := by
  intro T
  obtain ⟨W,hW,hx⟩ := hw.approach
  rw [hW]
  refine ⟨limit_rebase v.system.positive hx,fun a ha => ?_⟩
  rw [hw.channel] at hx
  have hM := Lookup.Symmetry.fixed_match hP.joint.rule hP.ready
  have hb := Lookup.Symmetry.close hν hS hp hQ v.system.covariance hc hψ hM hx
  exact Near.rebase v.system.positive (lt_of_le_of_lt
    (hb.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) ha)

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
