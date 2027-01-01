module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.SignedCell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cut

/-! Use the real arc once, both for the uniform spectral estimate
and for the exterior separation needed along the visited trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Letter.Packet.Field (Model)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixedEigen mem_eigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Joining.Lifting (Frame)
open Joining.Lifting.Lattice (base)
open Carrier.Balance (FixedOn)
open Carrier.Spin.Signal (Observes)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n N a : ℕ} {v : Model Q Δ m A} {d C : ℝ} {G : Reference.Source}
    {E : Submodule ℝ (space Q Δ)} {V : Hilbert v.q}

open Network.Eliminate (low)
open Network.Flow.Cut (Combination)
open Spherical.Permutation (sector)
open Letter.Packet.Field.Low (Outer band)
open NonGaussian (betaChi)
open Joining.Lifting.Change (Chart)

open Packet.Signed.Restart (Bundle)
open Packet.Restart (Approx)
open Meet.Restart.Tagged.Omit (Influence)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Annulus (within beyond)
open Letter.Packet.Sensor (Approaches step)
open Carrier.Contact (Words)

variable {I : Type} {l : Filter I} {P : I → FieldLaw 2} {δ : I → ℝ}
    {z : I → Letters A} {k : I → Kernel 2} {H : I → Reference.Source}
    {V : I → Reader A} {U : Reader A} {κ τ η c : ℝ}

local notation "RingAt" => fun μ : FieldLaw 2 =>
  Recovery.Separation.Conditional μ (within 0 v.radius.val) (beyond 0 v.radius.val)
    (Letter.Packet.Field.Annulus.band 0 v.radius.val)

open UniqueCFT.Report (Law)
open Carrier
open Carrier.Balance (Book)
open History (Stage)
open Passage (Parameters)

variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r : Tier.Route A (Word A m)} {J : Word A m → Law Y} {g : Y → A}
    {B' : Book (Word A m) Y} {s : List (Stage (Word A m × Y))}
    {u : Carrier.Balance.Track A r J g B'} {o : Parameters} {φ : RealTest}
    {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}

variable [l.NeBot] [l.IsCountablyGenerated]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem bands_of_experiment
    (hb : ∀ᶠ i in l, Bundle (P i) (δ i) v.K (z i) v.U.letter U (V i) v.a v.u κ τ)
    (hm : 1 ≤ m) (hG : ∀ᶠ i in l, Reference.Generates (H i) (P i))
    (h : ∀ᶠ i in l, o.Realizes ν v.U.letter v.K u s (z i))
    (hr : ∀ᶠ i in l, Division.Restores (P i) (fun n => Noise.fine (δ i) n (V i)))
    (hs : Network.Flow.Spectrum Q Δ) (ha : Spherical.Cell.SignedArc l Q Δ φ P δ)
    (hp : Spherical.PowerBound l H) (hP : Tendsto P l (𝓝 (normalizedLaw Q)))
    (hv : Approx l P δ v.K U V) (hu : Meet.Restart.Regular U)
    (hw : Approaches (normalizedLaw Q) (fun n => (step Δ v.K)^[n] U) v.W)
    (hκ : 0 < κ) (hη : 0 ≤ η) (hη' : (width m:ℝ)^3 * η^2 < 1)
    (hL : Influence v.K η) (ho : Outer v) (hin : Selection.Letter.Packet.Field.Low.Inner v)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hψ : ψ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S ψ) :
    Passage.Bands v.U.letter v.K l z ∧ Decorrelation.Cuts l P := by
  obtain ⟨k,F,arc,hf⟩ := arc_of_signed_cell hs (physical v) ha hG hp
  have ht : Reflection.Tests l P V (normalizedLaw Q) v.W :=
    Reflection.tests hv (hb.mono fun _ hi => hi.conformal) hw (physical v) hu hP ha.1 hG hp
  have hsep := divide_fields hb hm hG h hr
  obtain ⟨C,_,hg⟩ := Parameters.growth hm h
  have hd : 0 < o.d/4 := div_pos o.rate (by norm_num)
  exact ⟨bands_of_bundles arc hb hsep hG ht hκ hη hη' hL hd hg ho hin hν hS hψ hQ,
    Spherical.cuts hs (hf.mono fun _ hi => ⟨hi.1,hi.2.1⟩) arc.compact arc.fourth arc.cut⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
