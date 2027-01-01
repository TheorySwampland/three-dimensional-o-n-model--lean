module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Projection
import Mathlib.Tactic.NormNum

/-! At the physical center the spectral gap lets the same chart
use height three in the inverse estimate and the larger height in
the nearby spaces. -/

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

abbrev signedBase (v : Model Q Δ m A) :
    Packet.Signed.Scene (base v) v.radius (Classical.choose v.actual.positive) :=
  { Signed.fromScene (actual v) with μ := normalizedLaw Q, Δ := Δ }

abbrev ground (v : Model Q Δ m A) (p : ℝ) : Submodule ℝ (space Q Δ) :=
  sector (physical v) (Spherical.SignedLaw.of_orthogonal v.orthogonal) p

theorem ground_eq (v : Model Q Δ m A) (he : low Q Δ p = low Q Δ 3) :
    ground v p = ground v 3 := by
  change (low Q Δ p ⊓ _) ⊓ _ = (low Q Δ 3 ⊓ _) ⊓ _
  rw [he]

theorem ground_three (v : Model Q Δ m A) (he : low Q Δ p = low Q Δ 3) :
    Sector (ground v p) 3 := by
  rw [ground_eq v he]
  exact sector_valid (signedBase v) (physical v) 3

theorem ground_fixed (v : Model Q Δ m A) (p : ℝ) :
    ground v p ≤ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed v.system v.orthogonal := by
  rw [← Spherical.Permutation.base_fixed v.system (physical v) v.orthogonal]
  exact fun _ hw => hw.1.2

theorem ground_project (v : Model Q Δ m A) (he : low Q Δ p = low Q Δ 3)
    (hg : Reference.Generates G (normalizedLaw Q)) (n : ℕ) (V : Hilbert v.q)
    (ha : Spectrum.Admitted (base v) V) (hf : FixedOn (base v).strict n V) :
    let := v.system.finite 3
    (band Q Δ).starProjection (column (actual v) (physical v) hg n V) ∈ ground v p := by
  let := v.system.finite 3
  rw [ground_eq v he]
  exact projected_sector (signedBase v) (physical v) hg (by norm_num : (0:ℝ) ≤ 3) ha hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
