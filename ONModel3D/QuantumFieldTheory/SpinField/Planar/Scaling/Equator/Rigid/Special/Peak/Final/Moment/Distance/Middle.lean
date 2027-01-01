module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrable common majorant for the three-center term and the two means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


theorem middle (hδ : δ ∈ Ioc (0:ℝ) (1/2)) (hβ : 2*δ ≤ β)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (ht : 1 ≤ t) (hr : r ≤ t*D) (hx : d ≤ 2*t*D) :
    r * D^(-7-β) ≤ t*(2*t)^4 * fee δ D d := by
  have hp := zero_lt_one.trans_le hD
  have hh := zero_lt_one.trans_le ht
  have hc : D^(-3-δ) ≤ (2*t)^4 * d^(-3-δ) :=
    compare hδ hd hD (by linarith only [ht]) hx
  calc
    _ ≤ t*D * D^(-7-β) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = t * D^(-6-β) := by
      rw [mul_assoc,show -6-β = 1+(-7-β) by ring]
      conv_rhs => rw [rpow_add hp,rpow_one]
    _ ≤ t * D^((-3-δ)+(-3-δ)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hD (by linarith only [hβ])) hh.le
    _ ≤ _ := by
      rw [rpow_add hp]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
        (by positivity : 0 ≤ D^(-3-δ))) hh.le).trans_eq (by unfold fee; ring)

theorem product (hδ : δ ≤ β) (hd : 1 ≤ d) (hD : 1 ≤ D) (hr : r ≤ d+D) :
    r * (D^(-4-β)*d^(-4-β)) ≤ 2 * fee δ D d := by
  have hp := zero_lt_one.trans_le hD
  have hh := zero_lt_one.trans_le hd
  have hv : r ≤ 2*D*d := by
    linarith only [hr,le_mul_of_one_le_left hh.le hD,le_mul_of_one_le_right hp.le hd]

  refine (mul_le_mul_of_nonneg_right hv (by positivity :
    0 ≤ D^(-4-β)*d^(-4-β))).trans ?_
  have he : D * D^(-4-β) = D^(-3-β) := by
    conv_rhs => rw [show -3-β=1+(-4-β) by ring,rpow_add hp,rpow_one]
  have hf : d * d^(-4-β) = d^(-3-β) := by
    conv_rhs => rw [show -3-β=1+(-4-β) by ring,rpow_add hh,rpow_one]
  have hg : -3-β ≤ -3-δ := by linarith only [hδ]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul (he.trans_le (rpow_le_rpow_of_exponent_le hD hg))
      (hf.trans_le (rpow_le_rpow_of_exponent_le hd hg))
      (by positivity) (by positivity)) zero_le_two)

theorem first (y c : Point 2) : depth (y-c) ≤ depth c + ‖y‖ := by
  unfold depth
  linarith only [norm_sub_le y c]

theorem second (y c : Point 2) : depth c ≤ depth (y-c) + ‖y‖ := by
  have h := norm_sub_norm_le c y
  rw [norm_sub_rev] at h
  unfold depth
  linarith only [h]

theorem split (y c : Point 2) : ‖y‖ ≤ depth (y-c) + depth c := by
  unfold depth
  linarith only [norm_le_norm_sub_add y c]

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
