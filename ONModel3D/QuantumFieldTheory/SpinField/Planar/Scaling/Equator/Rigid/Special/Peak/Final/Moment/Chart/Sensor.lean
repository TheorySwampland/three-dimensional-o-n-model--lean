module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Drive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Estimate the physical derivative in the Hölder norm of its own sensor window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

def tariff (K : ℝ) := 243 * cost K * (K^2 * (exp 11)^3)

theorem tariff_pos (h : 1 ≤ K) : 0 < tariff K := by
  have hk := zero_lt_one.trans_le h
  have hc := hk.trans_le (cost_ge h)
  unfold tariff
  positivity

variable (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hg : Test 1 x g)
include h s d hg

theorem point (w : Window) (y : Point 2) :
    |driveTest F (F.source (cut w.f) ω) ω g y| ≤
      (tariff K*ρ^(9/4:ℝ)*tail L c x)/2 := by
  have hc := h.price.1
  have hp := zero_lt_one.trans_le hc
  have ht := (tail_mem d.size c x).1
  have hu := amplitude_pos hc d.unit.1
  by_cases hy : g y = 0
  · rw [driveTest,Pi.mul_apply,hy,mul_zero,abs_zero]
    have ha := tariff_pos hc
    have hh := d.unit.1
    positivity
  have hd := tail_transfer ((near_support hg hy).trans one_le_two) L c
  have hj : 2*K ≤ cost K := by
    unfold cost
    linarith only [sq_nonneg K,hp]
  rw [driveTest,Pi.mul_apply,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hg.bounded y)).trans
    ((driven h s d w y).trans ?_)
  exact (mul_le_mul (show K ≤ cost K / 2 by linarith only [hj])
    (mul_le_mul_of_nonneg_left hd hu.le)
    (mul_nonneg hu.le (tail_mem d.size c y).1.le)
    (hp.le.trans (by linarith only [hj]))).trans_eq (by unfold tariff amplitude; ring)

theorem sensor (hw : 1 ≤ w.f) (y z : Point 2) :
    |driveTest F (F.source (cut w.f) ω) ω g y - driveTest F (F.source (cut w.f) ω) ω g z| ≤
      tariff K*ρ^(9/4:ℝ)*tail L c x*dist y z^(1/8:ℝ) := by
  have hc := h.price.1
  have hp := zero_lt_one.trans_le hc
  have ht := (tail_mem d.size c x).1
  have hu := amplitude_pos hc d.unit.1
  have ha := tariff_pos hc
  have hh := d.unit.1
  by_cases hd : dist y z ≤ 1
  · by_cases hz : dist x z ≤ 2
    · have hj := hp.trans_le (cost_ge hc)
      exact (effect h s d hw hg hd).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (tail_transfer hz L c) hu.le) hj.le) (rpow_nonneg dist_nonneg _)).trans_eq
          (by unfold amplitude tariff; ring))
    have hy : g y = 0 := by
      by_contra hy
      exact hz ((dist_triangle x y z).trans (by linarith only [hd,near_support hg hy]))
    have he : g z = 0 := by
      by_contra he
      exact hz ((near_support hg he).trans one_le_two)
    simp only [driveTest,Pi.mul_apply,hy,he,mul_zero,sub_zero,abs_zero]
    positivity
  refine (abs_sub ..).trans ((add_le_add (point h s d hg w y) (point h s d hg w z)).trans ?_)
  rw [add_halves]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_rpow (le_of_not_ge hd) (by norm_num))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
