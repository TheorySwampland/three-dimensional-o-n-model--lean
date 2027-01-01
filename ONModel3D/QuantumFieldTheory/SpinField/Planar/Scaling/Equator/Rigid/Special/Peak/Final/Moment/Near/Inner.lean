module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Minor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both exact radiality and a first-order multiplier error give the same inner power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile (Primitive Count)
open Equator.Quiet.Profile.Insertion (Frame cut dyadicCost dyadicCost_ge)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Insertion (coefficient)

namespace Near

variable {F : Frame} {w : Window} {B H G K r d l M a q p C L u v : ℝ}
    {g : Primitive.Control} {S : Shell F.ν B g} {f ω : Point 2 → ℝ}
    {W X J : Site → ℝ} {i : Fin 3} {n : ℕ} {c : Point 2}

variable {f' ω' : Point 2 → ℝ} {R : ℝ}

def factor (p : ℝ) := 2 + 8*Count.volumeCost*dyadicCost p

theorem factor_pos (hp : 0 < p) : 0 < factor p := by
  have hv := Count.volumeCost_pos
  have := zero_lt_one.trans_le (dyadicCost_ge hp)
  unfold factor
  positivity

theorem inner (h : F.NearExchange S M a w.v K p) (hk : 0 ≤ K)
    (hu : w.v ≤ w.u) (hw : w.u ≤ S.μ*w.a) (ha : 0 < w.a)
    (hl : 0 < w.L) (hr : 128 ≤ w.a*exp F.t)
    (hd : 0 < d) (ht : S.W*d ≤ 1/8) (hc : d ≤ depth c/100)
    (hR : 1 ≤ R) (hH : |H| ≤ R) (hG : |G| ≤ R)
    (hf : F.PairSource S M p H G f ω) (hf' : F.PairSource S M p H G f' ω')
    (hj : Suitable F 1 c J) (i : Fin 3) :
    |∑ z ∈ box (F.extent w.L), F.ringMoment (cap F w d J) i z *
      (F.pair w.u w.v z f ω - F.pair w.u w.v z f' ω')| ≤
        factor S.η * (K*R^2*a^2) * d^S.η := by
  have h₁ := S.small.1
  have h₂ := factor_pos h₁
  have hn := zero_lt_one.trans_le (dyadicCost_ge h₁)
  have hv := Count.volumeCost_pos
  have hw' : 0 ≤ S.W := le_trans (by norm_num) S.wide.2
  rcases le_total d w.a with hd'|hd'
  · simp only [Frame.ringMoment,cap_zero hd' ha,zero_mul,Finset.sum_const_zero,abs_zero]
    positivity
  have ha' := (mul_le_mul_of_nonneg_left hd' hw').trans ht
  rcases hj with hJ|hJ
  · have hW := cap_window ha hl hJ hc

    have he := (h _ hR _ _ hH hG _ _ hf _ hu _ hw ha').2 d hd' ht _ _ hW i
    have he' := (h _ hR _ _ hH hG _ _ hf' _ hu _ hw ha').2 d hd' ht _ _ hW i
    simp only [mul_sub,Finset.sum_sub_distrib]
    refine (abs_sub ..).trans ((add_le_add he he').trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 2 ≤ factor S.η from le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
  have hW := cap_window ha hl (Weight.one F 1 c) hc
  let Y z := F.pair w.u w.v z f ω - F.pair w.u w.v z f' ω'
  have he (s : ℝ) (hs : s ∈ Icc w.a d) (z : Site) (hz : ‖F.position z‖ ∈ Icc s (2*s)) :
      |Y z| ≤ 2*(K*R^2*a^2)*s^(-5+S.η) := by
    have hs' := hw.trans (mul_le_mul_of_nonneg_left hs.1 S.fraction.1.le)
    have hl' := (mul_le_mul_of_nonneg_left hs.2 hw').trans ht
    have h₃ := (h _ hR _ _ hH hG _ _ hf _ hu _ hs' hl').1 _ hz
    have h₄ := (h _ hR _ _ hH hG _ _ hf' _ hu _ hs' hl').1 _ hz
    rw [abs_sub_comm] at h₄
    exact (abs_sub_le ..).trans ((add_le_add h₃ h₄).trans_eq (by ring))
  have hb := minor hW ha hd' hr h₁ (by positivity) hJ he i
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ring,ring]
    unfold Y
    split <;> ring
  · unfold factor
    linarith only [show 0 ≤ K*R^2*a^2*d^S.η by positivity]

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
