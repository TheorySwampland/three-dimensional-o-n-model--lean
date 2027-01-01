module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Assembly
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized first magnetic band supplies the odd kernel for
the supported ladder, with the same microscopic scale as the
even transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress.Shear.Positive (vacuum)
open Stress.Insertion.Radial (band_mono band_invariant UnitRadius flow_symm)
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn action_starProjection)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum (empty_fixed)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

namespace First

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4096

variable {Q : FieldLaw 2} {Δ p : ℝ} (s : Spectrum Q Δ) (hp : 0 ≤ p)
    [FiniteDimensional ℝ (low Q Δ Δ)]

local notation "G" => Coordinate.radial s hp
local notation "T" => action s.system s.orthogonal halfTurn
local notation "M" => low Q Δ Δ
local notation "J" => odd s hp

open Calibration.High (Supply)
open Stress.Insertion.Radial (band_lower)
open Stress.Multiple.Expansion (orthogonal_decay)
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    {m : ℕ} {L : odd s hp ≃L[ℝ] odd s hp}
local notation "B" => X.F.ratio.val

open Coordinate
open Network.Flow.Slot (Mass)
open QFTInfra.Foundation (Point)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Projection.Section (Mass X.F u) V)
    {v : Table.Map X.F.Tone} {K c : ℝ}


def oddFee (K : ℝ) := max 2 (2*K*overhead (graphRead s hp X a) (graphInsert s hp X a))

theorem kernel (hd : Δ ≤ p) (hg : Supply.Gap θ Q Δ d)
    (hγ : Δ + 4*θ ≤ d) (hf : a.Fits (off s hp) X.m.Q)
    (hk : 1 ≤ K) (w : Band.Sector X a (off s hp) m v L c K)
    {b : ℕ} (hb : (b:ℝ) = B^m) {t : ℝ} (ht : 0 < t)
    (ht' : t * (B^m)^(3-Δ) ∈ Set.Icc (1/2 : ℝ) 2) :
    Tower.Realizes b (3+4*θ) c (oddFee s hp X a K)
      ((small s hp).pull.comp (graphRead s hp X a))
      ((graphInsert s hp X a).comp (small s hp).push)
      (fun z => t • step X a m v z) := by
  obtain ⟨R,hr,hw⟩ := reduced s hp X a hd hg hγ hf hk w ht ht'
  have ho : 2 ≤ oddFee s hp X a K := le_max_left ..
  refine Tower.realize (L := R) (one_le_two.trans ho) (le_max_right ..) ho ?_ ?_ hw
  · rw [hb,show 3+(Δ+4*θ)-Δ = 3+4*θ by ring]
  intro x
  rw [hb]
  exact hr x

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
