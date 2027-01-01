module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Damping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Remainder

/-! Combine the physical estimates and both moving estimates with
one power and one price at a fixed moment order. -/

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
set_option maxHeartbeats 1600000 in
include h hp in
theorem Family.bounds (ho : Outer v) (hC : 0 < C) (j : ℕ) (hj : 2 ≤ j) :
    ∃ n : ℕ, ∃ t > (0:ℝ), ∃ E > (0:ℝ), LocalBound (base v) M₀ j n t E ∧
      ∀ᶠ i in l, LocalBound (y i) (M₁ i) j n t E := by
  obtain ⟨a,ha,heq⟩ := h.fixed
  obtain ⟨δ,hδ,hs,hL⟩ := h.influence
  have hc := Spherical.cuts (G := G') h.geometry.base (.of_forall fun i => ⟨hi i,si i⟩)
    h.geometry.compact h.geometry.fourth h.geometry.cut
  obtain ⟨n,t,ht,B,_,hb⟩ := moving_bound u si hi ri h.geometry.base h.geometry.compact
    h.geometry.fourth h.geometry.cut hc ha heq hδ hs hL hp h.positive v.wide hj hC
  obtain ⟨n₀,t₀,ht₀,B₀,hB₀,hb₀⟩ := ground_bound he hg r ho hC j hj
  have hP := hB₀.trans_le (le_max_left B₀ B)
  refine ⟨max n₀ n,min t₀ t,lt_min ht₀ ht,max B₀ B,hP,?_,?_⟩
  · exact hb₀.mono (le_max_left ..) (min_le_left ..) (le_max_left ..) hP.le
  · exact hb.mono fun _ hi' =>
      hi'.mono (le_max_right ..) (min_le_right ..) (le_max_right ..) hP.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
