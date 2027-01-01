module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare counts at the two unit radii by using the shorter hole in its own chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped Topology

namespace Unit

variable {F : Frame} {B : ℝ}


open Equator.Quiet.Profile.Insertion (Rate dyadicCost dyadicCost_ge)
open Rigid.Special.WallFilter (Reading Polar)

variable {C a p q M u l v b x : ℝ} {T : Rate F.ν}


theorem coefficient (hb : 0 < B) (F : Frame) (w s : ℝ) :
    (frame F B).coefficient (w/B) s = F.coefficient w (s+log B) := by
  rw [Frame.coefficient,Frame.count,flux hb,Frame.coefficient,Frame.count]
  simp only [frame]
  rw [show F.t + log B + s = F.t + (s+log B) by ring]

theorem count_shift (hb : 0 < B) (h : F.Chain T C a q x l 1)
    (h' : (frame F B).Chain T C (a * distortion B q) q v (u/B) 1)
    (hC : 0 < C) (hp : 0 < p) (hq : q ∈ Icc 0 p) (ha : exp (-x) ≤ a)
    (ha' : exp (-v) ≤ a) (hl : l ≤ B) (hu : u ≤ 1) (s : ℝ) :
    |(frame F B).coefficient 1 s - F.coefficient 1 (s+log B)| ≤
      budget T C p * a * stretch B (2*p) := by
  have ha₀ := (exp_pos _).trans_le ha
  have he := budget_positive T hC hp
  rcases le_total B 1 with hh|hh
  · have ha := count_change h hC hp hq.2 ha hl ⟨hb,hh⟩ (s+log B)
    rw [← coefficient hb F B s,div_self hb.ne'] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left
      ((inverse_bound hb hp.le).2.trans (stretch_double B hp.le)) (by positivity))
  have ha₁ := le_mul_of_one_le_right ha₀.le (unit_le B q hb)
  have ht := count_change h' hC hp hq.2 (ha'.trans ha₁)
    (div_le_div_of_nonneg_right hu hb.le) ⟨one_div_pos.mpr hb,(div_le_one hb).mpr hh⟩ s
  rw [coefficient hb,abs_sub_comm] at ht
  refine ht.trans ?_
  change budget T C p * (a*distortion B q) * (1/B)^(-p) ≤ _
  rw [← stretch_mul,← mul_assoc (budget T C p) a, mul_assoc (budget T C p * a)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (distortion_le hb hq) (inverse_bound hb hp.le).1
      (rpow_pos_of_pos (one_div_pos.mpr hb) _).le (exp_pos _).le) (by positivity)

theorem calibrated {D : ℝ} (hb : 0 < B) (h : F.Chain T C a q x l 1)
    (h' : (frame F B).Chain T C (a * distortion B q) q v (u/B) 1)
    (hC : 0 < C) (hp : 0 < p) (hq : q ∈ Icc 0 p) (ha : exp (-x) ≤ a)
    (ha' : exp (-v) ≤ a) (hl : l ≤ B) (hu : u ≤ 1)
    (hD : 0 < D) (hL : |log B| ≤ M/4)
    (hd : ∀ s, |s| ≤ M/2 → |F.coefficient 1 s| ≤ D*a*exp (2*p*|s|))
    (s : ℝ) (hs : |s| ≤ M/4) :
    |(frame F B).coefficient 1 s| ≤ (D+budget T C p)*(a*stretch B (2*p))*exp (2*p*|s|) := by
  have ht := count_shift hb h h' hC hp hq ha ha' hl hu s
  have he := abs_add_le s (log B)
  have hm := hd _ (show |s+log B| ≤ M/2 by linarith only [hL,hs,he])
  have hi := budget_positive T hC hp
  have hj := (exp_pos _).trans_le ha
  have hu' := exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*p))
  rw [mul_add,exp_add] at hu'
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ht)).trans ?_
  have hp' := mul_le_mul_of_nonneg_left hu' (mul_pos hD hj).le
  have he' := one_le_exp (show 0 ≤ 2*p*|s| by positivity)
  unfold stretch
  linarith only [hp',hm,mul_le_mul_of_nonneg_left he'
    (by positivity : 0 ≤ budget T C p*a*exp (2*p*|log B|))]

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
