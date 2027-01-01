module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first-moment exponent pays for both the concentrated core and the weak ambient field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}

variable {L T₀ : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K)

open Asymmetric (vacuum)
open Transport (Last Wall terminal power)
variable {i : Fin 3} {c : Point 2} {J : Site → ℝ}


variable {ν : Construction.Mesh.Grid.Law} {j β : ℝ}
open Transport (rate)

def fee (S : Shell ν B g) (U K L : ℝ) :=
  (2*Count.volumeCost * loss S U K L + |blend S U| * Transport.constant S) * dyadicCost S.η

theorem fee_nonneg (S : Shell ν B g) (hL : 0 ≤ L) : 0 ≤ fee S U K L := by
  have h₀ : 0 ≤ loss S U K L := hL.trans (le_max_left ..)
  have h₁ := Count.volumeCost_pos
  have h₂ := zero_lt_one.trans_le (dyadicCost_ge S.small.1)
  unfold fee Transport.constant
  positivity

theorem dominate (S : Shell ν B g) (hU : 1 ≤ U) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (h₀ : d*R^3 ≤ A) (ht : T₀ ≤ A) (ht' : 0 ≤ T₀) :
    full S U K L d H a R T₀ * dyadicCost S.η * R^S.η ≤
      fee S U K L * H^2 * a^2 * A * R^(-2+4*S.η) := by
  have he := hL.trans (show L ≤ loss S U K L from le_max_left ..)
  have hp := zero_lt_one.trans_le hR
  have hc := Count.volumeCost_pos
  have hh := zero_lt_one.trans_le (dyadicCost_ge S.small.1)
  have hs := ht'.trans ht
  have hf := S.small.1
  have h₁ : d*R^(1+3*S.η) ≤ A * R^(-2+3*S.η) := by
    rw [show 1+3*S.η = (↑(3:ℕ):ℝ) + (-2+3*S.η) by push_cast; ring,
      rpow_add hp,rpow_natCast,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₀ (by positivity)

  have h₂ : |rate S U d R T₀| * R^(-2+S.η) ≤
      |blend S U| *A * R^(-2+3*S.η)*H^2 := by
    exact (mul_le_mul (rate_le S hU h₀ hd hp.le ht ht')
      (rpow_le_rpow_of_exponent_le hR (by linarith only [hf] : -2+S.η ≤ -2+3*S.η))
      (by positivity) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH))
  have hv : 0 ≤ Transport.constant S := by unfold Transport.constant; positivity
  have hi := add_le_add
    (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 2*Count.volumeCost*loss S U K L*H^2*a^2 by positivity))
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Transport.constant S*a^2 by positivity))
  rw [show -2+4*S.η = -2+3*S.η+S.η by ring,rpow_add hp]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi hh.le) (rpow_nonneg hp.le S.η)).trans_eq ?_)
  · unfold full; ring
  unfold fee; ring

theorem finish (S : Shell ν B g) (hU : 1 ≤ U) (hL : 0 ≤ L)
    (hA : 1 ≤ A) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hK : 1 ≤ b) (hr : 0 < r) (hr' : r ≤ R)
    (hj : β ≤ j) (hβ : β ≤ 1/4) :
    full S U K L (thin A R) H a R (b*A^C*R^(-1-j)) * dyadicCost S.η * r^S.η ≤
      fee S U K L * H^2 * a^2 * (b*A^C) * R^(-3-β+4*S.η) := by
  have hp := zero_lt_one.trans_le hR
  have ha := zero_lt_one.trans_le hA
  have hk := zero_lt_one.trans_le hK
  have hd : 0 ≤ thin A R := by unfold thin; positivity
  have hc : A ≤ b*A^C := ((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hA hC)).trans
    (le_mul_of_one_le_left (by positivity) hK)
  have h₀ : thin A R*R^3 ≤ b*A^C*R^(-1-β) := by
    rw [thin,mul_assoc,← rpow_natCast R 3,← rpow_add hp]
    exact mul_le_mul hc (rpow_le_rpow_of_exponent_le hR
      (by push_cast; linarith only [hβ])) (by positivity) (by positivity)
  have ht : b*A^C*R^(-1-j) ≤ b*A^C*R^(-1-β) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hR (by linarith only [hj]))
      (by positivity)

  have hv := full_nonneg (U := U) (K := K) (H := H) (a := a) (T₀ := b*A^C*R^(-1-j))
    S hL hd hp.le
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le hr' S.small.1.le)
    (mul_nonneg hv (zero_le_one.trans (dyadicCost_ge S.small.1)))).trans ?_
  refine (dominate S hU hL hd hR hH h₀ ht (by positivity)).trans_eq ?_
  conv_rhs => rw [show -3-β+4*S.η = -1-β+(-2+4*S.η) by ring,rpow_add hp]
  ring

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
