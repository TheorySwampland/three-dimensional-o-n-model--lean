module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Refresh
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Tilt the refreshed block by a finite entropy test. Its expectation
of a bounded mark is also the linear part of a shifted log integral. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

open MeasureTheory Finset
open Scaling.Equator.Window.Ramp.Dual

variable {ι Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {R : Agreement ι Ω} {P : Measure Ω} {A B : Finset ι}


namespace Refresh

variable (w : Refresh R P B X) (u : Test Ω) {F Z : Ω → ℝ}

def score (x : Ω) (z : X) := Real.exp (u.f (w.put (x,z)))

def mass (x : Ω) := ∫ z, w.score u x z ∂w.ρ.toMeasure

def predict (F : Ω → ℝ) (x : Ω) :=
  (∫ z, w.score u x z * F (w.put (x,z)) ∂w.ρ.toMeasure) / w.mass u x

theorem positive (x : Ω) : 0 < w.mass u x :=
  (Real.exp_pos _).trans_eq (w.exponential u x)

theorem int_score (x : Ω) : Integrable (w.score u x) w.ρ.toMeasure :=
  (u.pull (fun z => w.put (x,z)) (w.fresh.measurable.comp
    (measurable_const.prodMk measurable_id))).int_exp _

theorem int_mark (x : Ω) (hf : Measurable F) (hb : ∀ p, |F p| ≤ 1) :
    Integrable (fun z => w.score u x z * F (w.put (x,z))) w.ρ.toMeasure := by
  have hm := w.fresh.measurable.comp ((measurable_const (a := x)).prodMk (measurable_id (α := X)))
  refine (w.int_score u x).mono' (((u.meas.comp hm).exp.mul (hf.comp hm)).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < w.score u x z from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _)

theorem measurable_predict (hf : Measurable F) : Measurable (w.predict u F) := by
  have hm := w.fresh.measurable
  have hw := (u.meas.comp hm).exp
  exact ((hw.mul (hf.comp hm)).stronglyMeasurable.integral_prod_right'
    (ν := w.ρ.toMeasure)).measurable.div
    (hw.stronglyMeasurable.integral_prod_right' (ν := w.ρ.toMeasure)).measurable

theorem predict_bound (hf : Measurable F) (hb : ∀ p, |F p| ≤ 1) (x : Ω) :
    |w.predict u F x| ≤ 1 := by
  rw [predict,abs_div,abs_of_pos (w.positive u x),div_le_one (w.positive u x)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (w.int_mark u x hf hb).abs (w.int_score u x) fun z => ?_)
  rw [abs_mul,abs_of_pos (show 0 < w.score u x z from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _)

theorem prediction_uses [DecidableEq ι] {u : Test Ω} (hu : Uses R (A ∪ B) u.f)
    (hf : Uses R B F) : Uses R A (w.predict u F) := by
  intro x y hxy
  have h₁ (z : X) : w.score u x z = w.score u y z := by
    apply congrArg Real.exp
    exact hu _ _ fun j hj => w.matchAt _ _ _ _ ((mem_union.mp hj).symm.imp_right (hxy j))
  have h₂ (z : X) : F (w.put (x,z)) = F (w.put (y,z)) :=
    hf _ _ fun j hj => w.matchAt _ _ _ _ (.inl hj)
  simp only [predict,mass,h₁,h₂]

def shift (hf : Measurable F) (hb : ∀ p, |F p| ≤ 1)
    (hz : Measurable Z) (hc : ∀ p, |Z p| ≤ 1) (t : ℝ) : Test Ω where
  f x := u.f x + t * (Z x * F x)
  meas := u.meas.add ((hz.mul hf).const_mul t)
  K := u.K + |t|
  bound x := by
    refine (abs_add_le ..).trans (add_le_add (u.bound x) ?_)
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hc _))

private theorem exponential_le {t x y : ℝ} (ht : |t| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Real.exp (t * (x * y)) ≤ (1+t^2) + t*x*y := by
  have he : |t * (x * y)| ≤ |t| := by
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) hy).trans hx)
  have hu := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (he.trans ht))
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  simp only [sq_abs] at hs
  linarith only [hu,hs]

theorem shift_le [DecidableEq ι] (hf : Measurable F) (hb : ∀ p, |F p| ≤ 1)
    (hz : Measurable Z) (hc : ∀ p, |Z p| ≤ 1) (hv : Uses R A Z) (hi : Disjoint A B)
    {t : ℝ} (ht : |t| ≤ 1) (x : Ω) :
    (w.averaged (shift u hf hb hz hc t)).f x ≤
      (w.averaged u).f x + (t^2 + t * (Z x * w.predict u F x)) := by
  let b := w.mass u x
  let M := ∫ z, w.score u x z * F (w.put (x,z)) ∂w.ρ.toMeasure
  have h : w.mass (shift u hf hb hz hc t) x ≤ (1+t^2)*b + t*Z x*M := by
    have h₁ := (w.int_score u x).const_mul (1+t^2)
    have h₂ := (w.int_mark u x hf hb).const_mul (t*Z x)
    simp only [b,M,mass,← integral_const_mul,← integral_add h₁ h₂]
    refine integral_mono (w.int_score _ x) (h₁.add h₂) fun z => ?_
    simp only [score,shift,w.unchanged hv hi,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (exponential_le ht (hc x) (hb _)) (Real.exp_pos _).le).trans_eq
      (by ring)
  rw [← Real.exp_le_exp,Real.exp_add,w.exponential,w.exponential]
  refine h.trans ?_
  have hn := w.positive u x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn.le)
  change _ ≤ b * (t^2 + t * (Z x * (M/b)) + 1)
  have : b ≠ 0 := hn.ne'
  field_simp
  linarith

end Refresh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
end
