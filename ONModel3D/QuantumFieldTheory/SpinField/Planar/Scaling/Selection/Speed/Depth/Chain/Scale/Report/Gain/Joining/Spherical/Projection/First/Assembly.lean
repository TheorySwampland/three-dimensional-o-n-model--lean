module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Restrict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Express the odd block in the same normalized graph space as
the background solution. Its small transfer and inverse bounds
now concern only the first magnetic level. -/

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

abbrev off : Projection.Section (low Q Δ p) J :=
  (Coordinate.radial s hp).projection (-1) (by norm_num)

abbrev graphRead := a.read (off s hp) X.m.Q

abbrev graphInsert := a.insert (off s hp) X.m.S

abbrev step (m : ℕ) (v : Table.Map X.F.Tone) (z : Point 2) : V →L[ℝ] V :=
  a.part (Band.deliver X m v z)

def layer (hf : a.Fits (off s hp) X.m.Q)
    (w : Band.Sector X a (off s hp) m v L c K) (z : Point 2) :
    Layer (step X a m v z) (graphRead s hp X a) (graphInsert s hp X a) L K ((B^m)^(-d)) where
  A := w.shape z
  read := hf.project X.m.project_S
  low := w.exact_on z
  cost := w.price z
  high := w.high z

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem scale (w : Band.Sector X a (off s hp) m v L c K) (x : J) :
    includeOdd s hp (L x) = (X.m.t^m) (includeOdd s hp x) := by
  have h := w.scale x
  rw [X.inclusion] at h
  exact h

abbrev small := Section.orthogonal («G» := J) (first s hp)

theorem reduced (hd : Δ ≤ p) (hg : Supply.Gap θ Q Δ d)
    (hγ : Δ + 4*θ ≤ d) (hf : a.Fits (off s hp) X.m.Q)
    (hK : 1 ≤ K) (w : Band.Sector X a (off s hp) m v L c K)
    {t : ℝ} (ht : 0 < t) (ht' : t * (B^m)^(3-Δ) ∈ Set.Icc (1/2 : ℝ) 2) :
    ∃ R : first s hp ≃L[ℝ] first s hp,
      (∀ x, ‖R.symm x‖ ≤ 2*(B^m)^3*‖x‖) ∧
      ∀ z, ∃ A : Layer (t • step X a m v z)
        ((small s hp).pull.comp (graphRead s hp X a)) ((graphInsert s hp X a).comp (small s hp).push)
        R (2*K*overhead (graphRead s hp X a) (graphInsert s hp X a)) ((B^m)^(-(3+(Δ+4*θ)-Δ))),
        ‖z‖ ≤ c → ‖1 - ((small s hp).pull.comp (graphRead s hp X a)).comp A.A‖ ≤ 1/2 := by
  have hB : 1 ≤ B^m := one_le_pow₀ X.large.le
  have hm := scale s hp X a w
  obtain ⟨R,he,hr⟩ := back s hp X hm
  obtain ⟨hi,ho⟩ := Section.orthogonal_norm (first s hp)
  refine ⟨normalize R t ht,normalize_bound ht (inverse_power (zero_lt_one.trans_le hB) ht'.1) hr,
    fun z => ?_⟩
  let r := layer s hp X a hf w z
  obtain ⟨A,ha⟩ := r.recover (small s hp) hi he hK hB ht ht'.2
    (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg hγ))
    (front s hp X hd hg hm)
  refine ⟨A,fun hz => ?_⟩
  rw [ha]
  exact r.near (small s hp) hi ho (w.near z hz)

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
