module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two bounds for the field difference, one retaining the
parameter distance and one retaining the spatial distance,
give a half power in each variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

def delta (t t' : ℝ) (c d : Point 2) := |t-t'|+‖c-d‖

theorem delta_nonneg (t t' : ℝ) (c d : Point 2) : 0 ≤ delta t t' c d :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

theorem delta_le (h : At E s t c) (k : At E s t' d) :
    √(delta t t' c d) ≤ 5*E := by
  have he : E ≤ E^2 := by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans h.one) h.one
  have ht (r : ℝ) (hr : exp r ≤ exp 1*E^3) : r ≤ 3*E := by
    have hp := zero_lt_one.trans_le h.one
    have hl := log_le_log (exp_pos _) hr
    rw [log_exp,log_mul (exp_pos _).ne' (pow_pos hp _).ne',log_exp,log_pow] at hl
    push_cast at hl
    linarith only [hl,log_le_sub_one_of_pos hp]
  have hu := abs_sub t t'
  rw [abs_of_nonneg h.time,abs_of_nonneg k.time] at hu
  rw [sqrt_le_iff]
  unfold delta
  exact ⟨mul_nonneg (by norm_num) (zero_le_one.trans h.one),
    by linarith only [he,h.one,hu,ht t h.late,ht t' k.late,norm_sub_le c d,h.center,k.center]⟩

theorem holder {a D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (ha : |a| ≤ L*D) (hb : |a| ≤ L*‖y‖) : |a| ≤ L * √D * √‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hd,sq_sqrt (norm_nonneg _)]
  rw [sq (|a|)]
  exact (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hl hd)).trans_eq (by ring)

theorem delta_factor (h : At E s t c) (k : At E s t' d) :
    delta t t' c d ≤ 5*E * √(delta t t' c d) :=
  (sq_sqrt (delta_nonneg ..)).symm.le.trans (by
    rw [sq]; exact mul_le_mul_of_nonneg_right (delta_le h k) (sqrt_nonneg _))

theorem price_pos (hb : 1 ≤ B) (he : 1 ≤ E) : 0 < variation B E :=
  zero_lt_one.trans_le ((amplitude_ge hb he).trans (variation_ge hb he))

def payment (B E : ℝ) := 5*E*variation B E

theorem payment_ge (hb : 1 ≤ B) (he : 1 ≤ E) : 2*variation B E ≤ payment B E :=
  mul_le_mul_of_nonneg_right (by linarith only [he]) (price_pos hb he).le

theorem At.difference (h : At E s t c) (k : At E s t' d) (hb : Constants F.ν B)
    (hw : 1 ≤ w.f) :
    Size (Single.field F w t s c - Single.field F w t' s d)
      (payment B E * √(delta t t' c d)) := by
  let f := Single.field F w t s c
  let g := Single.field F w t' s d
  have hp := price_pos hb.price.1 h.one
  have hw' := zero_lt_one.trans_le hw
  have hm := payment_ge hb.price.1 h.one
  have hn := (mul_pos two_pos hp).le.trans hm
  refine ⟨(h.field_continuous hb.free w c).sub (k.field_continuous hb.free w d),
    (field_compact _ hw' ..).sub (field_compact _ hw' ..),by positivity,?_,?_⟩
  · intro y
    refine (h.price_change k hb hw y).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Source.Lattice.chartDecay_le y) hp.le)
      (delta_factor h k) (delta_nonneg ..)
      (mul_nonneg hp.le (Source.Decay.positive y).le)).trans_eq (by unfold payment; ring)
  intro y _
  refine holder (delta_nonneg ..) hn ?_ ?_
  · have ht (y) : |f y - g y| ≤ variation B E * delta t t' c d :=
      (h.price_change k hb hw y).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hp.le ((Source.Lattice.chartDecay_le _).trans
          (Source.Decay.unit _))) (delta_nonneg ..))
    refine (abs_sub _ _).trans ((add_le_add (ht y) (ht 0)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (delta_nonneg ..)
  · change |f y - g y - (f 0 - g 0)| ≤ _
    rw [show f y - g y - (f 0 - g 0) = f y - f 0 - (g y - g 0) by ring]
    refine (abs_sub _ _).trans ((add_le_add (h.spatial hb hw c y 0) (k.spatial hb hw d y 0)).trans ?_)
    rw [sub_zero,← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
