module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Recovery

/-! Recover both magnetic colors with the same signed field, normalized center, and fixed reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

open Joining.Packet.Restart (Approx)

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

open Recovery.Letter.Restart.Symmetry (bits)
open Spherical.Cell (SignedArc Residue)
open Lookup.Symmetry.Interval.Leg (Cell)

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {d₁ : I → ℝ} {q₁ : I → Letters (A × Tag.Bits)} {ζ a : ℝ}

set_option maxHeartbeats 700000 in
theorem recover (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hv : SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (ha : τ < a) (hr : Spherical.Cell.SignedRecovery Q Δ (Packet.probe Q c ψ) e ξ ζ a)
    (hm : Tendsto P l (𝓝 (normalizedLaw Q)))
    (hA : SignedArc l Q Δ (Packet.probe Q c ψ) P d₁)
    (hL : ∀ᶠ i in l, ∃ H T, Realization v.K (rebase Q c (reader h ψ ξ)) H T (P i) (q₁ i)) :
    let U := rebase Q c (reader h ψ ξ)
    ∃ ε ∈ Set.Ioc τ a, ∃ κ > (0:ℝ), ∃ V : I → Reader (A × Tag.Bits),
      Approx l P d₁ v.K U V ∧
      ∀ᶠ i in l, Bundle (P i) (d₁ i) v.K (q₁ i) v.U.letter U (V i) v.a v.u κ ε ∧
        d₁ i < Δ+ζ ∧ Residue (P i) (Packet.probe Q c ψ) (V i) (Δ+ζ) := by
  intro U
  obtain ⟨hlim,hn⟩ := Joining.Packet.Restart.physical hp hQ hc hP hw
  have hh : SignedValid Q Δ c ψ v.U.letter (reader h ψ ξ) v.K τ := by
    rw [hw.action,hw.channel]
    exact hv
  have he : Turns v.U.letter U := by rw [hw.action]; exact hu.covariant
  have hcell : v.K.cell = (box m).erase 0 := by rw [hw.channel]; rfl
  obtain ⟨ε',hε',κ,hκ,V,hV,hB⟩ := hh.family ha hcell (hu.inside.tight le_rfl) he
    (Meet.Restart.Tagged.regular h ψ ξ) hlim hn hm hA hL
  have hready := hr ρ U (Signal.marker h) l P d₁ hA
  refine ⟨ε',hε',κ,hκ,V,hV,?_⟩
  filter_upwards [hB,hready] with i hi hrec
  have hs := hi.fixed.equivariant
  rw [hw.action] at hs
  exact ⟨hi,hrec.1,hrec.2 (V i) v.a hi.fixed.actual.inside v.actual.narrow hs
    (lt_of_lt_of_le hi.fixed.near hε'.2)⟩

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
