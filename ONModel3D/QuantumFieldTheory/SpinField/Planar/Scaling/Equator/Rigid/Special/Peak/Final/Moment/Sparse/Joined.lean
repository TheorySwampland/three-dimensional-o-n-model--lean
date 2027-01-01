module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Microscopic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One summable price for the two replacements up to the last radius. -/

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

variable {L : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K) (y : Range F S f ω a d H r)

def loss {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (U K L : ℝ) :=
  max L ((3*(S.D+1) + U*(8*S.W)^3)*K^2)

theorem radius_middle (hr : 0 < r) (hh : r ≤ R) (hR : 1 ≤ R)
    (he : ε ≤ S.η) :
    r^4 * (max 1 r)^(-3+4*ε) ≤ R^(1+3*S.η)*r^S.η := by
  rcases le_total r 1 with hs|hs
  · rw [max_eq_left hs,one_rpow,mul_one,← rpow_natCast]
    have hp := S.small
    exact (rpow_le_rpow_of_exponent_ge hr hs
      (by push_cast; linarith only [hp.2] : S.η ≤ ((4:ℕ):ℝ))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hR (by linarith only [hp.1])))
  rw [max_eq_right hs,← rpow_natCast,← rpow_add hr]
  have hp := S.small.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow hr.le hh (by linarith only [hp] : 0 ≤ 1+3*S.η)) (by positivity))
  rw [← rpow_add hr]
  exact rpow_le_rpow_of_exponent_le hs (by push_cast; linarith only [he])

theorem radius_small (S : Shell F.ν B g) (hr : r ∈ Ioc (0:ℝ) 1) (hR : 1 ≤ R) :
    r^4*r^(-(15/4+2*S.η)) ≤ R^(1+3*S.η)*r^S.η := by
  rw [← rpow_natCast,← rpow_add hr.1]
  exact (rpow_le_rpow_of_exponent_ge hr.1 hr.2
    (by push_cast; linarith only [S.small.2] : S.η ≤ ((4:ℕ):ℝ) + -(15/4+2*S.η))).trans
    (le_mul_of_one_le_left (rpow_nonneg hr.1.le _)
      (one_le_rpow hR (by linarith only [S.small.1])))

include s h y

theorem joined (hr : W.a ≤ r) (hw : r ≤ 8*W.L) (he : ε ≤ S.η)
    (hR : 1 ≤ R) (hd : r ≤ R)
    (hn : (S.N:ℝ) ≤ S.T.margin*b*exp F.t)
    (hn' : 1 ≤ S.T.margin*b*exp F.t)
    (hL : Growth S L) (hL' : 0 ≤ L) (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    |F.mean f (F.insert W.u 0 f ω * F.insert W.v z f ω) -
        F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤
      (loss S U K L * d * H^2 * a^2 * R^(1+3*S.η)) * r^S.η / r^4 := by
  have h₀ := (s.aperture.trans s.inner).trans (s.outer.trans
    (mul_le_mul_of_nonneg_left hr S.fraction.1.le))
  have hp := pos_of_mul_pos_right (s.fixed.ready.positive.trans_le h₀) S.fraction.1.le
  have hh := y.size.1
  rw [le_div_iff₀ (by positivity : 0 < r^4)]
  rcases le_total (S.W*r) (1/8) with ht|ht
  · have hs := (small_range s y hr ht).radius
    have hm := microscopic s y hr ht hz hL
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r^4)).trans ?_
    have hi := mul_le_mul_of_nonneg_left (radius_small S hs hR)
      (by positivity : 0 ≤ L*d*H^2*a^2)
    have ha := mul_le_mul_of_nonneg_right (show L ≤ loss S U K L from le_max_left ..)
      (by positivity : 0 ≤ d*H^2*a^2*R^(1+3*S.η)*r^S.η)
    exact (le_trans (le_of_eq (by ring)) hi).trans (le_trans (le_of_eq (by ring))
      (ha.trans_eq (by ring)))

  have hm := macroscopic s h y hp hw (by linarith only [ht]) hz hn hn'
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r^4)).trans ?_
  let D₁ := (3*(S.D+1) + U*(8*S.W)^3)*K^2
  have hD : 0 ≤ D₁ := by
    have h₁ := S.separate.pos
    have h₂ := s.unit
    have h₃ : 0 < S.W := by linarith only [S.wide.2]
    unfold D₁
    positivity
  have hi := mul_le_mul_of_nonneg_left (radius_middle hp hd hR he)
    (by positivity : 0 ≤ D₁*d*H^2*a^2)
  have ha := mul_le_mul_of_nonneg_right (show D₁ ≤ loss S U K L from le_max_right ..)
    (by positivity : 0 ≤ d*H^2*a^2*R^(1+3*S.η)*r^S.η)
  exact (le_trans (le_of_eq (by unfold D₁; ring)) hi).trans (le_trans (le_of_eq (by ring))
    (ha.trans_eq (by ring)))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
