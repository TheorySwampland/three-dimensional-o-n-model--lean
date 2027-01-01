module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Source.Physical

/-! Restrict to real indices with the measured data, then transport
the band conclusion back to the original filter. -/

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

variable [l.NeBot] [l.IsCountablyGenerated]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem bands_of_bundles (h : Arc l P k δ Q Δ)
    (hb : ∀ᶠ i in l, Bundle (P i) (δ i) v.K (z i) v.U.letter U (V i) v.a v.u κ τ)
    (hs : ∀ᶠ i in l, RingAt (P i))
    (hH : ∀ᶠ i in l, Reference.Generates (H i) (P i))
    (ht : Reflection.Tests l P V (normalizedLaw Q) v.W)
    (hκ : 0 < κ) (hη : 0 ≤ η) (hη' : (width m:ℝ)^3 * η^2 < 1)
    (hL : Influence v.K η) (hc : 0 < c)
    (hg : ∀ᶠ i in l, ∀ x : Spectrum.Base v.U.letter v.K (z i), GrowthBound x c C)
    (ho : Outer v) (hin : Selection.Letter.Packet.Field.Low.Inner v)
    {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hψ : ψ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S ψ) :
    Passage.Bands v.U.letter v.K l z := by
  obtain ⟨_,hG⟩ := Packet.generates hν hS hψ hQ
  let S₀ := {i : I | Bundle (P i) (δ i) v.K (z i) v.U.letter U (V i) v.a v.u κ τ ∧
    RingAt (P i) ∧ Reference.Generates (H i) (P i) ∧ Data (P i) (k i) (δ i)}
  have h₀ : S₀ ∈ l := hb.and (hs.and (hH.and h.motion.near))
  let b : S₀ → I := Subtype.val
  have hr : Set.range b ∈ l := mem_of_superset h₀ fun i hi => ⟨⟨i,hi⟩,rfl⟩
  have := (inferInstance : l.NeBot).comap_of_range_mem hr
  have hbt : Tendsto b (comap b l) l := tendsto_comap
  have hf := family_of_bundles (z := z ∘ b) (U := U) (V := V ∘ b) (v := v)
    (τ := τ) (h.along hbt) (fun i => i.property.1) (fun i => i.property.2.1)
    (ht.restrict hr) hκ hη hη' hL hc (hbt.eventually hg)
  exact bands_of_restriction (z := z) h₀
    (hf.bands (G' := H ∘ b) hG (fun i => i.property.2.2.2)
      (fun i => i.property.2.2.1) ho hin hν hS hψ hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
