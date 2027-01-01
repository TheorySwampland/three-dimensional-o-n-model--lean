module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Decay

/-! Data on a sequence of stationary scenes. The spectral and
probabilistic tests are all taken along the same filter. -/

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

structure Family (v : Model Q Δ m A) (l : Filter I) {z : I → Letters A}
    {y : ∀ i, Spectrum.Base v.U.letter v.K (z i)}
    (u : ∀ i, Scene (y i) R κ) (k : I → Kernel 2) : Prop where
  geometry : Arc l (fun i => (u i).μ) k (fun i => (u i).Δ) Q Δ
  words : Words l z v.q
  tests : Reflection.Tests l (fun i => (u i).μ) (fun i => (u i).W) (normalizedLaw Q) v.W
  fixed : ∃ a ≤ (1/2:ℝ), ∀ᶠ i in l, (u i).u = a
  influence : ∃ δ ≥ (0:ℝ), (width m:ℝ)^3 * δ^2 < 1 ∧ Influence v.K δ
  positive : 0 < κ
  growth : ∃ c > (0:ℝ), ∃ C : ℝ, ∀ᶠ i in l, GrowthBound (y i) c C

theorem Family.restrict (h : Family v l u k) {S : Set I} (hs : S ∈ l) :
    Family v (comap (Subtype.val : S → I) l)
      (z := fun i => z i.val) (y := fun i => y i.val) (fun i => u i.val) (fun i => k i.val) := by
  let b : S → I := Subtype.val
  have hr : Set.range b ∈ l := mem_of_superset hs fun i hi => ⟨⟨i,hi⟩,rfl⟩
  have hb : Tendsto b (comap b l) l := tendsto_comap
  obtain ⟨a,ha,he⟩ := h.fixed
  obtain ⟨c,hc,C,hg⟩ := h.growth
  exact ⟨h.geometry.along hb,fun X t => (h.words X t).comp hb,Reflection.Tests.restrict h.tests hr,
    ⟨a,ha,hb.eventually he⟩,h.influence,h.positive,⟨c,hc,C,hb.eventually hg⟩⟩

theorem Family.lower (v : Model Q Δ m A) {z : I → Letters A}
    (y : ∀ i, Spectrum.Base v.U.letter v.K (z i)) :
    ∃ η > (0:ℝ), ∀ i, Lower (z i) η := by
  obtain ⟨η,hη,h⟩ := v.K.positive
  refine ⟨η,hη,fun i => ?_⟩
  have hi := v.K.lower (z i) hη.le h
  rwa [(y i).fixed] at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
