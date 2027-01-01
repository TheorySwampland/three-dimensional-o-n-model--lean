module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Alignment

/-! Expose the same selected route for calibrated comparisons and for the physical chart family. The common lower bound can be decreased after choosing the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter MeasureTheory Reference Stress Critical Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Selection.Letter.Period (StationaryCoordinates)
open Carrier.Spin.Run (Aligned Comparisons)
open Carrier.Tier (Route)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {c : Spacing} {m : ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q₀ r n : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d ξ θ δ τ η γ t : ℝ} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {φ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q₀ r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {B H χ η' ε₀ δ₀ : ℝ}

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2400000 in
theorem assembled (a : Comparisons hν hS p Q Δ m ε₀ δ₀)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hη' : 0 < η') (hε' : ε ≤ η') (hδ : η' ≤ δ₀) (hε : ε ≤ ε₀) (hη : η ≤ 1/2)
    (u : Lookup.Prepared hν hS p Q Δ c h hψ φ ξ θ δ τ η γ t g D m)
    (hrun : Ladder.Runs hν hS p Q c h hψ ξ g m ((width m:ℝ)^Δ) t D η')
    (ha : Adapted f R φ) (hi : Invariant ψ) (hg : Arranged g)
    (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D)
    (hjoint : (Meet.Restart.joint hν S p Q c).NeBot)
    (v : Model Q Δ m (A × Tag.Bits)) (w : Lookup.Witness hν S p c h ψ ξ τ g t D φ v)
    (he : Low.Outer v) {b : ℕ} (su : Low.Setup v b)
    (data : StationaryCoordinates v.K su.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates su.dynamics.Q) v.q su.dynamics.F) :
    ∃ route, Assembled hν S p c v (Tagged.reader h ψ ξ)
      (Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D)
      data.detector ε η' route := by
  obtain ⟨route,hr,hgo⟩ := Trace.route hp hQ hjoint u hrun hη'
  have hker {K J : Channel (width m) (A × Tag.Bits)}
      (hk : K = J) (hc : Meet.Mixing.Interior K) (hj : Meet.Mixing.Interior J) :
      Meet.Terminal.rule hc 0 = Meet.Terminal.rule hj 0 := by subst J; rfl
  have hbase : route.kernel = Meet.Terminal.rule v.interior 0 :=
    hr.trans (hker w.channel.symm _ _)
  refine ⟨route,hbase,?_,?_⟩
  · intro L
    obtain ⟨hacc,hvalid⟩ := hgo L
    have hpair := a hε hη u ha hi hg hD hjoint v w he su data L hacc η' hη' hε' hδ route hr hvalid
    refine ⟨hpair.1,?_⟩
    let y := Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L
    exact Eq.mp (congrArg₂ (fun K β => Passage.Registered ν K β route v.q
      (Chain.axis ν S p Q m L) y data.detector ε η') w.channel.symm w.action.symm) hpair.2
  intro L
  obtain ⟨⟨b⟩,hP,ht,⟨κ₀,hκ,hκ',hrp⟩,hs⟩ := Reading.station (L := L) hp hQ hjoint u w ha hi hg hD
  refine ⟨κ₀,hκ,hκ',fun {_} hk hk' => ⟨⟨b,hbase,_,hP,ht,?_,(hs route hbase).and (hgo L).2⟩⟩⟩
  exact hrp.mono fun _ hh => Carrier.Tier.reported_mono hh hk hk' hε'
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
