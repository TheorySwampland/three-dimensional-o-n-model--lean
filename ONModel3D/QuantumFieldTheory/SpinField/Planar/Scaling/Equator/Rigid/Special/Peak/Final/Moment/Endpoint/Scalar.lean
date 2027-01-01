module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve a quarter power of radius for pairing one scalar with a point on the opposite wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Endpoint

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Moment.Trial (Run)
open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {j : Site} {d e V : ℝ}

theorem scalar (ha : 0 < a) (hb : b ∈ Ioc (0:ℝ) 1) (hd : d ∈ Icc b 1)
    (hq : q ≤ 1/8) (he : e ≤ a) (hp : 0 ≤ e) (W : ℝ) :
    |a⁻¹| * (W * (a*d^(-(3+q)) + e)) ≤ 2*|W| *b^(-(25/8:ℝ)) := by
  have hi := hb.1
  have ht := hi.trans_le hd.1
  have hm : d^(-(3+q)) ≤ b^(-(25/8:ℝ)) :=
    (rpow_le_rpow_of_exponent_ge ht hd.2
      (by linarith only [hq] : -(25/8:ℝ) ≤ -(3+q))).trans
      (rpow_le_rpow_of_nonpos hi hd.1 (by norm_num))
  have hw : 1 ≤ b^(-(25/8:ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hi hb.2 (by norm_num)
  rw [abs_of_pos (inv_pos.mpr ha)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self W) (add_le_add
    (mul_le_mul_of_nonneg_left hm ha.le) (he.trans (le_mul_of_one_le_right ha.le hw)))
    (by positivity) (abs_nonneg W)) (inv_pos.mpr ha).le).trans_eq ?_
  rw [← mul_add, mul_left_comm,inv_mul_cancel_left₀ ha.ne']
  ring

theorem short (P : Pricing ν B) (T : Rate ν) {σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioc (0:ℝ) 1) (hd : d ∈ Icc b 1)
    (hq : q ≤ 1/8) (he : exp (-(X/8)) ≤ a) (hc : |e/a| ≤ V*b^(-(1:ℝ))) (hv : 0 ≤ V) :
    |a⁻¹| * Equator.Quiet.Profile.Insertion.Short.cost P T C K H σ a q X d e ≤
      Source.Expansion.wallCharge P T C K H σ V*b^(-(25/8:ℝ)) := by
  rw [Equator.Quiet.Profile.Insertion.Short.cost,mul_add,Source.Expansion.wallCharge,add_mul _ _ (b^(-(25/8:ℝ)))]
  refine add_le_add (scalar ha hb hd hq he (exp_pos _).le _) ?_
  rw [← mul_assoc,mul_left_comm,← abs_mul,← div_eq_inv_mul]
  have hd' := hb.1.trans_le hd.1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hc
    (abs_nonneg _) (abs_nonneg _)) (rpow_nonneg hd'.le _)).trans ?_
  rw [← mul_assoc,mul_assoc _ (b^(-(1:ℝ)))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) hv)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hb.1 hd.1
    (by norm_num : -(3/4:ℝ) ≤ 0)) (rpow_nonneg hb.1.le _)).trans ?_
  rw [← rpow_add hb.1]
  exact rpow_le_rpow_of_exponent_ge hb.1 hb.2 (by norm_num)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
