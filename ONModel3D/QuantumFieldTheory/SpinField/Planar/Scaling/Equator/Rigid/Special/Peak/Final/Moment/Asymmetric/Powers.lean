module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic of the two scales. The distant excess pays for the loss
in the scalar prediction and the change of unit uses the near scale only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem pos : 0 < d := zero_lt_one.trans_le x.size
theorem posR : 0 < R := zero_lt_one.trans_le x.far_large
theorem cost : 0 < β := x.limit.pos
theorem fee_pos : 0 < H := zero_lt_one.trans_le x.height
theorem depth_price : 0 < price ε d := rpow_pos_of_pos x.pos _
theorem price_pos : 0 < price ε R := rpow_pos_of_pos x.posR _
theorem result_pos : 0 < result ε R := mul_pos x.price_pos (rpow_pos_of_pos x.posR _)
theorem compensation : d^(-power ε) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos x.size (by linarith only [x.limit.exponent.1])

theorem converted (he : power ε ≤ t) :
    (R/unitSize d)^(-t) ≤ β*d^(power ε)*R^(-power ε) := by
  refine (rpow_le_rpow_of_exponent_le x.room (neg_le_neg he)).trans ?_
  rw [div_rpow x.posR.le (zero_le_one.trans x.scaled),div_eq_mul_inv (R^(-power ε)),
    ← rpow_neg (zero_le_one.trans x.scaled),neg_neg,unitSize,mul_rpow (by norm_num) x.pos.le,
    mul_comm (R^(-power ε))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x.limit.edge (rpow_nonneg x.pos.le _))
    (rpow_nonneg x.posR.le _)

theorem restored_transfer (he : power ε ≤ t) :
    price ε R * (R/unitSize d)^(-t) * d^(-power ε) ≤ β*result ε R := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (x.converted he) x.price_pos.le)
    (rpow_nonneg x.pos.le _)).trans_eq ?_
  rw [rpow_neg x.pos.le]
  unfold result
  have := rpow_pos_of_pos x.pos (power ε)
  field_simp

theorem small_unit (hd : d = β) (he : power ε ≤ t) :
    price ε R * (R/unitSize d)^(-t) ≤ β^3*result ε R := by
  have hp := x.cost
  have hi : d^(power ε) ≤ β^2 := by
    rw [hd,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le x.limit.unit (by push_cast; linarith only [x.limit.exponent.2])
  have hv := (x.converted he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi hp.le) (rpow_nonneg x.posR.le _))
  exact (mul_le_mul_of_nonneg_left hv x.price_pos.le).trans_eq (by unfold result; ring)

theorem small_loss (hd : d = β) : 1 ≤ β^3*price ε d := by
  have hp := x.cost
  rw [price,hd,rpow_add hp,rpow_neg hp.le,rpow_ofNat]
  field_simp
  exact one_le_rpow x.limit.unit (by linarith only [x.excess.small.1])

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
