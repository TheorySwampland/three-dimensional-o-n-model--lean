module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum all complete and truncated shells from the inner aperture up to the dilute region. -/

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

include s h

theorem first_moment (ha : Transport.Local F S.P f l R d U)
    (hT : 0 ≤ T₀) (ht : Last F f R T₀)
    (hr : W.a ≤ r) (hw : r ≤ 8*W.L) (he : ε ≤ S.η)
    (hR : R ≤ exp (g.c*M)) (hd : S.W*r ≤ R)
    (hn : (S.N:ℝ) ≤ S.T.margin*b*exp F.t)
    (hn' : 1 ≤ S.T.margin*b*exp F.t)
    (hL : Growth S L) (hL' : 0 ≤ L)
    (hy : ∀ u ∈ Icc W.a r, Range F S f ω a d H u)
    (hc : 10^4*R ≤ depth c) (hj : Suitable F 1 c J) (i : Fin 3) :
    |∑ z ∈ box (F.extent W.L), F.ringMoment (Near.cap F W r J) i z *
      rawPair F W f ω z| ≤ full S U K L d H a R T₀ * dyadicCost S.η * r^S.η := by
  have hu := Near.depth_scale s.toPacket
  have h₀ := pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 128).trans_le hu) (exp_pos _).le
  have h₁ := h₀.trans_le hr
  have h₂ := Transport.build s.toPacket hr hd hR
  have h₃ := zero_lt_one.trans_le (s.test.trans s.edge)
  have hy' : r ≤ depth c/100 := by linarith only [h₂.grow,hd,h₁,hc]
  have h₄ : 0 ≤ full S U K L d H a R T₀ := full_nonneg S hL' ha.size.1.le h₂.last_pos.le
  have hh (u) (hu : u ∈ Icc W.a r) : S.W*u ≤ R :=
    (mul_le_mul_of_nonneg_left hu.2 (by linarith only [S.wide.2])).trans hd

  rcases hj with hj|hj
  · have hf := Near.cap_window h₀ h₃ hj hy'
    refine hf.series h₀ hr hu h₄ S.small.1 i ?_
    intro u hu z hz
    simpa only [Pi.one_apply,one_mul] using measure s h hu.1 (hu.2.trans hw) he hR
      (hh u hu) hn hn' hL hL' ha hT ht (hy u hu) (J := 1) (Or.inl rfl) hz i
  have hf := Near.cap_window h₀ h₃ (Weight.one F 1 c) hy'
  let Y z := J z * rawPair F W f ω z
  have hb (u : ℝ) (hu : u ∈ Icc W.a r) (z) (hz : ‖F.position z‖ ∈ Icc u (2*u)) :
      |J z| ≤ u/R := by
    refine (hj z).trans ((min_le_right ..).trans ?_)
    rw [one_mul,div_le_div_iff₀ (zero_lt_one.trans_le (depth_one c)) h₂.last_pos]
    have hp := h₀.trans_le hu.1
    exact (mul_le_mul_of_nonneg_right hz.2 h₂.last_pos.le).trans
      (by linarith only [mul_le_mul_of_nonneg_left hc hp.le,mul_pos hp h₂.last_pos])
  have hg := hf.series (X := Y) h₀ hr hu h₄ S.small.1 i (fun u hu _ hz =>
    measure s h hu.1 (hu.2.trans hw) he hR (hh u hu) hn hn' hL hL' ha hT ht
      (hy u hu) (Or.inr (hb _ hu)) hz i)
  refine le_trans (le_of_eq ?_) hg
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Near.ring,Near.ring]
  unfold Y
  split <;> ring

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
