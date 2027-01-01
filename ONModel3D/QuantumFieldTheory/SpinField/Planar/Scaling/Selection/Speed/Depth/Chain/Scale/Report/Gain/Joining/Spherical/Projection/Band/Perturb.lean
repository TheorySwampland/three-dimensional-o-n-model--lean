module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the finite renewal at the actual arc parameter.
Fix the block length before shrinking the arc, so the same small
neighborhood controls its high and low responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

def recover (n : ℕ) (v : W) (L : U ≃L[ℝ] U) : U →L[ℝ] E :=
  (X.arc n v).comp (X.m.S.comp L.symm.toContinuousLinearMap)

theorem transverse {n : ℕ} {v : W}
    (he : ‖X.arc n v - X.m.lift n‖ ≤ ((X.m.a*B^3)⁻¹)^n)
    (x : E) (hx : X.m.Q x = 0) :
    ‖X.arc n v x‖ ≤ (1+X.m.gain) * ((X.m.a*B^3)⁻¹)^n * ‖x‖ := by
  have hi := (X.arc n v - X.m.lift n).le_of_opNorm_le he x
  rw [_root_.sub_apply] at hi
  exact (norm_le_norm_sub_add _ (X.m.lift n x)).trans
    ((add_le_add hi (X.m.high n x hx)).trans_eq (by ring))

set_option maxRecDepth 4096 in
theorem restore {n : ℕ} {v : W} {L : U ≃L[ℝ] U}
    (hp : p ≤ 3) (h : ∀ x, X.m.i (L x) = (X.m.t^n) (X.m.i x))
    (he : ‖X.arc n v - X.m.lift n‖ ≤ ((X.m.a*B^3)⁻¹)^n) :
    ‖recover X n v L - packet X.m‖ ≤
      (1+X.m.gain)*‖X.m.S‖ * (((X.m.a*B^3)⁻¹)^n * (B^n)^3) := by
  have hb : 0 < B := X.F.ratio.property
  have ha : 0 < X.m.a := X.m.positive
  have hg : 0 ≤ X.m.gain := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hz := X.m.decompose (X.m.S (L.symm x)) (X.m.S x) n
    (by rw [X.m.project_S,X.m.project_S,← h,L.apply_symm_apply])
  let y := X.m.S (L.symm x)
  have hy : ‖y‖ ≤ ‖X.m.S‖ * ((B^n)^3 * ‖x‖) :=
    (X.m.S.le_opNorm (L.symm x)).trans (mul_le_mul_of_nonneg_left (cubic X hp h x) (norm_nonneg X.m.S))

  have h₀ := (X.arc n v - X.m.lift n).le_of_opNorm_le he y
  have hh : ‖X.m.remnant n‖ ≤ X.m.gain * ((X.m.a*B^3)⁻¹)^n :=
    Calibration.High.residual_le X.h X.c X.m.v X.m.r ha n
  have h₁ := (X.m.remnant n).le_of_opNorm_le hh y
  change ‖X.arc n v y - packet X.m x‖ ≤ _
  rw [_root_.sub_apply] at h₀
  change X.m.lift n y = X.m.remnant n y + packet X.m x at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X.m.lift n y) _).trans ?_
  rw [hz,add_sub_cancel_right]
  rw [hz] at h₀
  refine (add_le_add h₀ h₁).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
