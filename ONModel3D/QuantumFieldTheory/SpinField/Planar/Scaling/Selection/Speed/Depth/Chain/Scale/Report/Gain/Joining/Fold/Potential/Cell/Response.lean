module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Linked

/-! The quotient for a fixed real test follows the same interpolation nodes as the background partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open UniqueCFT.Report (Law)
open Meet.Taylor (partition response series partition_unit series_coeff)
open scoped Classical

variable {n i j : ℕ} {x y : Pair}
    {Ω : Type} [Fintype Ω] (p : Law Ω)

set_option maxHeartbeats 700000


def quotient (H g : Ω → Direction) : Direction :=
  mean p (fun x => Shield.tilt (H x) * g x) * (mean p (fun x => Shield.tilt (H x)))⁻¹

theorem numerator_ray (L f : Ω → ℝ) :
    mean p (fun x => f x • Shield.tilt (ray (L x))) = series p L f := by
  ext k
  rw [mean,map_sum,series_coeff,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Shield.tilt,ray,← smul_eq_C_mul,
    ← rescale_eq_subst,coeff_rescale,coeff_exp]
  simp [div_eq_mul_inv]

variable {H : Ω → Direction} (h : ∀ x, constantCoeff (H x) = 0)
include h

theorem numerator_link (f : Ω → ℝ) (n : ℕ) :
    linked n (mean p (fun x => Shield.tilt (H x) * C (f x)),fun t => series p (path n H t) f) := by
  have ht := linked.mean p (f := fun x => f x • (Shield.tilt (H x),
    fun t => Shield.tilt (ray (curve n (H x) t)))) fun x =>
      ((curve_link (h x) n).tilt (h x) (fun _ => ray_zero _)).smul _
  have ha (x : Ω) : Shield.tilt (H x) * C (f x) = f x • Shield.tilt (H x) := by
    rw [smul_eq_C_mul,mul_comm]
  simp_rw [ha,← numerator_ray]
  exact ht

theorem response_link (f : Ω → ℝ) (n : ℕ) :
    linked n (quotient p H (fun x => C (f x)),fun t => response p (path n H t) f) := by
  have hi := (denominator_link p h n).inv (constant_mean p (fun x => Shield.tilt_unit (h x)))
    (fun t => (coeff_zero_eq_constantCoeff_apply _).symm.trans (partition_unit _ _))
  exact (numerator_link p h f n).mul hi

theorem response_expansion (f : Ω → ℝ) (n : ℕ) :
    coeff n (quotient p H (fun x => C (f x))) =
      ∑ i ∈ range (n+1), Update.Power.extract (n^2) n
        (fun t => coeff i (response p (path n H t) f)) :=
  (response_link p h f n).coefficient


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
