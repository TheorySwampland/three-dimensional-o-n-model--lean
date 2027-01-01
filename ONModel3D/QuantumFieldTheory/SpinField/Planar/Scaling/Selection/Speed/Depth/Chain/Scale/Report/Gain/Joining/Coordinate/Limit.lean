module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Uniform
import Mathlib.Tactic.Linarith

/-! Pass the projected labels to the limit after restricting to
the actual ranks. The sector at height three is the reference. -/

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

variable (h : Family v l u k)
    [l.IsCountablyGenerated] [l.NeBot]
    (hg : Reference.Generates G (normalizedLaw Q))
    (si : ∀ i, Data (u i).μ (k i) (u i).Δ)
    (hi : ∀ i, Reference.Generates (G' i) (u i).μ)
    (hp : 3 < p) (he : low Q Δ p = low Q Δ 3)

variable [FiniteDimensional ℝ (ground v p)]
    [∀ i, FiniteDimensional ℝ (layer (k i) (u i).Δ p)]
    [∀ i, FiniteDimensional ℝ (sector (si i) (u i).signed p)]
    {f : Fin N → Combination}
    (r : Spherical.Rank.Chart (ground v p) f C)
    (ri : ∀ i, Spherical.Rank.Chart (sector (si i) (u i).signed p) f C)

local notation "M₀" => read (actual v) (physical v) hg (ground_three v he) (Spherical.Rank.Chart.coord r)
local notation "M₁" => fun i =>
  Signed.read (u i) (si i) (hi i) (sector_valid (u i) (si i) p) (Spherical.Rank.Chart.coord (ri i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [l.NeBot] in
include h hp in
theorem Family.readings (hD : p < D) (hD' : low Q Δ D = low Q Δ 3)
    (ht : ∀ x : Combination,
      Strong l (fun i => Spherical.Permutation.part (u i).μ (k i) (u i).Δ p
        (labels (k i) (u i).Δ x)) ((ground v p).starProjection (labels (normalizedKernel Q) Δ x))) :
    Varies l M₀ M₁ := by
  have hgap : Gap l k (fun i => (u i).Δ) (normalizedKernel Q) Δ p := by
    refine ⟨by linarith only [hp],v.system.finite p,⟨3,D,hp,hD,he,hD'.trans he.symm⟩,
      fun i => Spherical.Rank.whole (k i) (u i).Δ p,?_⟩
    exact .of_forall fun i => ⟨inferInstance,Spherical.Rank.whole_eq inferInstance⟩
  refine varies_of_chart (signedBase v) (physical v) hg u si hi (ground_three v he)
    (fun i => sector_valid (u i) (si i) p) h.words h.tests h.geometry.motion h.geometry.compact
    hgap hp.le r ri ?_
  intro t
  have hpart (i : I) := Spherical.Permutation.part_eq (p := p) (si i) (u i).signed
  simpa only [hpart] using! ht (f t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
