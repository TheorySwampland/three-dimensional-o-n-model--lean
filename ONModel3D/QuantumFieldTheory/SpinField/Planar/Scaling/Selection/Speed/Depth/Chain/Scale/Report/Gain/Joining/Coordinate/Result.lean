module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Measured
import Mathlib.Tactic.Linarith

/-! Choose the cutoff and finite labels on the physical model first,
then restrict to the large set on which they form charts. -/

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

open Packet.Signed (Scene)
open Spherical (Strong labels)
open Spherical.Forecast (layer)
open Spherical.Permutation (sector sector_finite)
open Carrier.Contact (Words)
open Meet.Restart.Tagged.Omit (Influence)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {I : Type} {l : Filter I} {R : Spacing} {κ D : ℝ}
    {z : I → Letters A} {y : ∀ i, Spectrum.Base v.U.letter v.K (z i)}
    {k : I → Kernel 2} {G' : I → Reference.Source}
    {u : ∀ i, Scene (y i) R κ}

theorem bands_of_restriction {L : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {S : Set I} (hs : S ∈ l)
    (hb : Passage.Bands β L (comap (Subtype.val : S → I) l) (fun i => z i.val)) :
    Passage.Bands β L l z := by
  intro j hj
  obtain ⟨n,c,hc,C,hC,h⟩ := hb j hj
  refine ⟨n,c,hc,C,hC,?_⟩
  filter_upwards [hs,eventually_comap.mp h] with i hi ht
  exact ht ⟨i,hi⟩ rfl

variable [l.IsCountablyGenerated] [l.NeBot]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem Family.bands (h : Family v l u k)
    (hg : Reference.Generates G (normalizedLaw Q))
    (si : ∀ i, Data (u i).μ (k i) (u i).Δ)
    (hi : ∀ i, Reference.Generates (G' i) (u i).μ)
    (ho : Outer v) (hin : Selection.Letter.Packet.Field.Low.Inner v)
    {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hψ : ψ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S ψ) :
    Passage.Bands v.U.letter v.K l z := by
  obtain ⟨p,hp,D,hD,he,hD'⟩ := cut_height h.geometry.base
  obtain ⟨f,C,hC,⟨r⟩,hchart,hpart⟩ := Spherical.Permutation.uniform h.geometry.base
    h.geometry.cut h.geometry.motion (.of_forall fun i => (u i).signed)
    hp (by linarith only [hp]) hD (by linarith only [hp,hD]) hD' he
  let S₀ := {i : I | FiniteDimensional ℝ (layer (k i) (u i).Δ p) ∧
    Nonempty (Spherical.Rank.Chart (sector (si i) (u i).signed p) f C)}
  have hs : S₀ ∈ l := hchart.mono fun i ht => ⟨ht.1,(ht.2 (si i) (u i).signed).2⟩
  let b : S₀ → I := Subtype.val
  have hr : Set.range b ∈ l := mem_of_superset hs fun i hx => ⟨⟨i,hx⟩,rfl⟩
  have := (inferInstance : l.NeBot).comap_of_range_mem hr
  let _ := v.system.finite p
  let _ := sector_finite (physical v) (Spherical.SignedLaw.of_orthogonal v.orthogonal) p
  let _ : ∀ i : S₀, FiniteDimensional ℝ (layer (k (b i)) (u (b i)).Δ p) :=
    fun i => i.property.1
  let _ : ∀ i : S₀, FiniteDimensional ℝ (sector (si (b i)) (u (b i)).signed p) :=
    fun i => sector_finite (si (b i)) (u (b i)).signed p
  let ri (i : S₀) := i.property.2.some
  refine bands_of_restriction (z := z) hs ?_
  exact (h.restrict hs).with_charts hg (fun i => si (b i)) (fun i => hi (b i))
    hp he r ri hD hD' (zero_lt_one.trans_le hC) (fun x => strong_subtype hs (hpart x))
    ho hin hν hS hψ hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
