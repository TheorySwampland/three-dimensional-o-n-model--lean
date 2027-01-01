module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Counter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Account for a scale change without dividing by the sampled exponent. -/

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

def stretch (B p : ℝ) := exp (p*|log B|)

theorem stretch_ge (B : ℝ) (hp : 0 ≤ p) : 1 ≤ stretch B p :=
  one_le_exp (mul_nonneg hp (abs_nonneg _))

theorem stretch_mul (B p : ℝ) : stretch B p * stretch B p = stretch B (2*p) := by
  rw [stretch,stretch,← exp_add,← add_mul,two_mul]

theorem stretch_double (B : ℝ) (hp : 0 ≤ p) : stretch B p ≤ stretch B (2*p) := by
  rw [← stretch_mul]
  exact le_mul_of_one_le_left (exp_pos _).le (stretch_ge B hp)

theorem distortion_le (hb : 0 < B) (hq : q ∈ Icc 0 p) :
    distortion B q ≤ stretch B p := by
  rw [distortion,stretch,rpow_def_of_pos hb,rpow_def_of_pos hb]
  have hh := mul_le_mul_of_nonneg_right hq.2 (abs_nonneg (log B))
  have hx := mul_le_mul_of_nonneg_right (le_abs_self (log B)) hq.1
  have hy := mul_le_mul_of_nonneg_right (neg_le_abs (log B)) hq.1
  exact max_le (exp_le_exp.mpr (by linarith only [hh,hx]))
    (exp_le_exp.mpr (by linarith only [hh,hy]))

theorem stretch_le (hb : 0 < B) (p : ℝ) :
    stretch B p ≤ B^p + B^(-p) := by
  rw [stretch,rpow_def_of_pos hb,rpow_def_of_pos hb]
  rcases le_total 0 (log B) with hi|hi
  · rw [abs_of_nonneg hi,mul_comm p]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hi,show p * -log B = log B * -p by ring]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem inverse_bound (hb : 0 < B) (hp : 0 ≤ p) :
    (1/B)^(-p) ≤ stretch B p ∧ B^(-p) ≤ stretch B p := by
  rw [one_div,inv_rpow hb.le,← rpow_neg hb.le,neg_neg]
  have ht := distortion_le hb (show p ∈ Icc (0:ℝ) p from ⟨hp,le_rfl⟩)
  exact ⟨(le_max_left ..).trans ht,(le_max_right ..).trans ht⟩

def budget {ν : Construction.Mesh.Grid.Law} (T : Rate ν) (C p : ℝ) := (T.trace C + T.noise C) * dyadicCost p

theorem budget_positive {ν : Construction.Mesh.Grid.Law} (T : Rate ν) (hC : 0 < C) (hp : 0 < p) : 0 < budget T C p := by
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := zero_lt_one.trans_le (dyadicCost_ge hp)
  unfold budget Rate.trace Rate.noise
  positivity

theorem count_change (h : F.Chain T C a q x l 1)
    (hC : 0 < C) (hp : 0 < p) (hq : q ≤ p) (ha : exp (-x) ≤ a)
    (hl : l ≤ b) (hb : b ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    |F.coefficient b s - F.coefficient 1 s| ≤ budget T C p * a * b^(-p) := by
  have he := (h.slice hl le_rfl).correction hb.1 hb.2 le_rfl hp hq 0 (fun _ => s)
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := zero_lt_one.trans_le (dyadicCost_ge hp)
  have hn : 0 ≤ T.noise C := by unfold Rate.noise; positivity
  refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hn)) h₃.le)
      (rpow_pos_of_pos hb.1 _).le).trans_eq ?_)
  unfold budget
  ring

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
