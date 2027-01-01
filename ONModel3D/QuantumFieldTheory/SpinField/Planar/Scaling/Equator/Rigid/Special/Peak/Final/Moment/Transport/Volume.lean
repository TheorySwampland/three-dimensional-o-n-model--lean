module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Wall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local volume exponent dominates the chosen polar power even without a minor weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


def volume {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (L : ℝ) :=
  (S.P.C + L)*8^3*S.W^(9/4:ℝ)

def bill {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (L d R H : ℝ) :=
  S.E.C * spend S.P L (1+3*S.η) d R H + S.E.D * volume S L * d * R^3

namespace Wall

variable (h : Wall F S r R)
include h

theorem normalize (hd : 0 ≤ d) (hL : 1 ≤ L) :
    allowance S.P d R L * expense (8*(S.W*r)) ≤
      volume S L * d * R^3 * (8192*r/R)^(power S) := by
  have hr := h.positive
  have hn := h.last_pos
  have hv : 0 < S.W := by linarith only [S.wide.2]
  have hp := S.P.field.positive
  have he : R^(3/4:ℝ)*R^(9/4:ℝ) = R^3 := by
    rw [← rpow_add hn,show (3:ℝ)/4+9/4 = (3:ℕ) by norm_num,rpow_natCast]
  have ht : (8:ℝ)^(3/4:ℝ)*8^(9/4:ℝ) = 8^3 := by
    rw [← rpow_add (by norm_num),show (3:ℝ)/4+9/4 = (3:ℕ) by norm_num,rpow_natCast]
  have hai : (r/R)^(9/4:ℝ) ≤ (8192*r/R)^(power S) :=
    (rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hn).mpr
      (h.grow.trans h.order)) (power_mem S).2.le).trans
      (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (by linarith only [hr]) hn.le) (power_mem S).1)

  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hai
    (by unfold volume; positivity : 0 ≤ volume S L * d * R^3))
  rw [allowance,expense,volume,← he,← ht,mul_rpow (by norm_num) hn.le,
    mul_rpow (by norm_num) (mul_pos hv hr).le,mul_rpow hv.le hr.le,div_rpow hr.le hn.le]
  field_simp

theorem reduce :
    r / R * (8192*r/R)^(1+3*S.η) ≤ (8192*r/R)^(power S) := by
  have hr := h.positive
  have hd := h.last_pos
  conv_rhs => rw [show power S = 1+(1+3*S.η) by unfold power; ring,rpow_add (by positivity),rpow_one]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith only [hr] : r ≤ 8192*r) hd.le) (by positivity)

end Wall

theorem spend_nonneg {ν : Construction.Mesh.Grid.Law} {P : Pricing ν B} (hL : 1 ≤ L)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hH : 0 ≤ H) (hs : s < 9/4) :
    0 ≤ spend P L s d R H := by
  have ha := P.field.positive
  have he := transferCost_pos P.wall.pos
    (show 0 < (P.C+L)*8^(3/4:ℝ) by positivity) hs
  unfold spend
  positivity

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
