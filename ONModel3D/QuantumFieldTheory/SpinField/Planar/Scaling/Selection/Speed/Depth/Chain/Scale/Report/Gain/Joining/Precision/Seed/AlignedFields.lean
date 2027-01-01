module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Rebuild
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! The alphabet, measured channel, estimates and physical seed stay
fixed when the cubic frame is supplied by the graded template. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (of_measured)
open Selection.Letter.Packet.Sensor (step)
open Chain.Scale.Report.Gain.Ladder (tri Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)

open Chain.Scale.Cap.Physical (Stationary stationary_packet tolerance)
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Selection.Return.Local.Smooth (Available)
open scoped Topology
open Equator.Law (dimension)
open Selection.Letter.Period.Magnetic.Short.Free (Fields physical_fields)
open Network.Eliminate (low)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Selection.Letter.Packet.Field (Model)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {e : Tag.Gain} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q r n : ℕ} {f : Piece.Row q r → RealTest} {ψ : RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {ε d : ℝ}


open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Chain.Scale.Cap.Physical (Design CanChoose)
open Network.Flow (Spectrum)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {c : Spacing} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {ξ θ δ τ α γ t : ℝ} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {η σ ε₀ : ℝ} {m l : ℕ} {sp : Spectrum Q Δ}

theorem Evidence.aligned_fields
    (ha : Evidence hν hS p Q Δ c h hψ ρ ξ θ δ τ α γ t g D η σ m)
    (hc : CanChoose ν S p ε₀) (he : ε ≤ ε₀) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ = dimension p Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (y : OrthonormalBasis (Fin l) ℝ (fixedEigen sp.system sp.orthogonal 3)) :
    ∃ (v : Model Q Δ m (A × Tag.Bits)) (s : Stationary v)
      (hv : Witness hν S p c h ψ ξ τ g t D ρ v)
      (hp₀ : 0 < entry v.system v.W 0 0) (z : Design v y) (W : Fields z.coordinates (Δ+2*σ)),
      s.rank = l ∧ v.K = Lookup.channel ψ f g m ((width m:ℝ)^Δ) D ∧
      Radial.Magnetic.Word.Survey.Verified v ∧ W.seed.Cubic ∧
      W.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀ := by
  obtain ⟨_,_,_,_,_,v,s,hv,hp₀,U,_,hr,hu,hs⟩ := ha
  obtain ⟨hrank,z,W,hW⟩ := hc.rebuild hν hS hp hw hQ hΔ hσ hgap hl he hv.visits s U y
  exact ⟨v,s,hv,hp₀,z,W,hrank,hv.channel,hr,hW.symm ▸ hu,hW.trans hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
