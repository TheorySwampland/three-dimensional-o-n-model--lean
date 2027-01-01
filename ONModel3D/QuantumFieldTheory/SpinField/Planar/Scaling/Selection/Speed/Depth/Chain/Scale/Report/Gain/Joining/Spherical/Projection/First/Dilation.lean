module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the genuine radial dynamics to estimate the discarded
odd coordinates. No bound on the full inverse enters the
first-band normalization. -/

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

theorem power {x : ℝ} (hx : 0 < x) (y : ℝ) (n : ℕ) :
    (x^y)^n = (x^n)^y := by
  rw [← Real.rpow_mul_natCast hx.le,mul_comm y,Real.rpow_mul hx.le,Real.rpow_natCast]

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem invariant : ∀ x ∈ M, X.m.t x ∈ M := by
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  rw [X.dilation]
  exact band_invariant X.valid.geometry.conformal X.valid.geometry.bounded ht Δ

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem invariant_perp : ∀ x ∈ Mᗮ, X.m.t x ∈ Mᗮ := by
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  intro x hx y hy
  rw [X.dilation]
  exact (flow_symm X.valid.geometry.conformal X.valid.geometry.bounded ht y x).symm.trans
    (hx _ (band_invariant X.valid.geometry.conformal X.valid.geometry.bounded ht Δ _ hy))

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem back (h : ∀ x, includeOdd s hp (L x) = (X.m.t^m) (includeOdd s hp x)) :
    ∃ R : first s hp ≃L[ℝ] first s hp, (∀ x, (R x).val = L x.val) ∧
      ‖R.symm.toContinuousLinearMap‖ ≤ (B^m)^Δ := by
  rw [← power X.F.ratio.property]
  refine inverse (E := J) (H := space Q Δ) (includeOdd s hp) M (Real.rpow_nonneg X.F.ratio.property.le _) (invariant X) ?_ h
  intro y hy
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  have hv := band_lower X.valid.geometry.conformal X.valid.geometry.bounded hy ht
  rw [Real.inv_rpow X.F.ratio.property.le,Real.rpow_neg X.F.ratio.property.le,inv_inv] at hv
  rw [X.dilation]
  exact hv

theorem front (hd : Δ ≤ p) (hg : Supply.Gap θ Q Δ d)
    (h : ∀ x, includeOdd s hp (L x) = (X.m.t^m) (includeOdd s hp x))
    (x : J) (hx : (Section.orthogonal («G» := J) (first s hp)).pull x = 0) :
    ‖L x‖ ≤ (B^m)^(-(Δ+4*θ)) * ‖x‖ := by
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  have hT (y) (hy : y ∈ Mᗮ) : ‖X.m.t y‖ ≤ B^(-(Δ+4*θ)) * ‖y‖ := by
    have hz : y ∈ (low Q Δ (Δ+4*θ))ᗮ := by rw [hg.spectrum]; exact hy
    have hu := orthogonal_decay X.valid.geometry.conformal X.valid.geometry.bounded
      (by linarith only [s.positive,hg.positive] : 0 ≤ Δ+4*θ) ht hz
    rw [Real.inv_rpow X.F.ratio.property.le,← Real.rpow_neg X.F.ratio.property.le] at hu
    rw [X.dilation]
    exact hu
  rw [← (includeOdd s hp).norm_map (L x),← (includeOdd s hp).norm_map x,h,← power X.F.ratio.property]
  exact remainder_bound _ (Real.rpow_nonneg X.F.ratio.property.le _) (invariant_perp X)
    hT (complement s hp hd hx) m

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
