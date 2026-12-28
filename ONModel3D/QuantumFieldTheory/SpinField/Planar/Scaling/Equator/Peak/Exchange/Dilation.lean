module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Edge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! Integrate the dilation term in the curvature equation by parts.
All differentiability hypotheses concern the finite chart itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Real Set MeasureTheory

/-- The differentiated profile occurs only in the open interval. -/
structure Smooth (x : ℝ) (f g : ℝ → ℝ) : Prop where
  left : ContinuousOn f (band x)
  right : ContinuousOn g (band x)
  deriv : ∀ s ∈ Ioo (exp (-x)) (exp x), HasDerivAt f (g s) s

def dilation (f g : ℝ → ℝ) (s : ℝ) : ℝ := 2 * s * g s - 3 * f s

variable {x s : ℝ} {f g : ℝ → ℝ}

theorem Smooth.continuous (h : Smooth x f g) : ContinuousOn (dilation f g) (band x) :=
  ((continuousOn_const.mul continuousOn_id).mul h.right).sub (continuousOn_const.mul h.left)

theorem mask_deriv (w : Cutoff) (hx : 4 ≤ exp x) (s : ℝ) :
    HasDerivAt (mask w x) (deriv (left w x) s + deriv (upper x) s) s := by
  have hl := ((left_smooth w x).differentiable (by simp) s).hasDerivAt
  have hu := ((upper_smooth x).differentiable (by simp) s).hasDerivAt
  have he : deriv (left w x) s * upper x s = deriv (left w x) s := by
    by_cases h : deriv (left w x) s = 0
    · rw [h, zero_mul]
    · have hs := (left_deriv w h).2.trans (gap hx).1
      rw [upper_one (by linarith only [hs, hx]), mul_one]
  have he' : left w x s * deriv (upper x) s = deriv (upper x) s := by
    by_cases h : deriv (upper x) s = 0
    · rw [h, mul_zero]
    · have hs := (gap hx).2.trans (upper_deriv h).1
      rw [left_on w ((gap hx).1.trans hs), one_mul]
  have hd := hl.mul hu
  rw [he, he'] at hd
  exact hd

theorem trim (hx : 4 ≤ exp x) (hs : ∀ s, f s ≠ 0 → s ∈ band x) :
    (∫ s in Ioi (0 : ℝ), f s) = ∫ s in exp (-x)..exp x, f s := by
  rw [intervalIntegral.integral_of_le (ordered hx), ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s ht =>
    by_contra fun h => ht ((exp_pos (-x)).trans_le (hs s h).1))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s ht =>
      by_contra fun h => ht (hs s h))).symm

theorem weighted_deriv (hs : 0 < s) (hf : HasDerivAt f (g s) s) :
    HasDerivAt (fun t => 2 * (f t * t ^ (-(3 / 2) : ℝ))) (density (dilation f g) s) s := by
  have hp := hasDerivAt_rpow_const (p := -(3 / 2)) (Or.inl hs.ne')
  convert! (hf.mul hp).const_mul 2 using 1
  rw [density, dilation, show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]
  have he : s ^ (-(3 / 2) : ℝ) = s ^ (-(5 / 2) : ℝ) * s := by
    rw [← Real.rpow_add_one hs.ne', show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num]
  rw [he]
  ring

theorem edge_integrable {u : ℝ → ℝ} (hu : Continuous (deriv u))
    (hs : ∀ s, deriv u s ≠ 0 → s ∈ band x) (hf : ContinuousOn f (band x)) :
    IntegrableOn (edge u f) (Ioi 0) := by
  refine compact_integrable (a := exp (-x)) (b := exp x) ?_
    (fun s h => hs s (left_ne_zero_of_mul h))
  exact hu.continuousOn.mul (hf.mul
    (continuousOn_id.rpow_const fun _ h => Or.inl ((exp_pos _).trans_le h.1).ne'))

theorem parts (w : Cutoff) (hx : 4 ≤ exp x) (hf : Smooth x f g) :
    w.reading x (dilation f g) = -(2 * π ^ 2) *
      ((∫ s in Ioi (0 : ℝ), edge (left w x) f s) + ∫ s in Ioi (0 : ℝ), edge (upper x) f s) := by
  let P (s : ℝ) := 2 * (f s * s ^ (-(3 / 2) : ℝ))
  let W' (s : ℝ) := deriv (left w x) s + deriv (upper x) s
  have hu : uIcc (exp (-x)) (exp x) = band x := uIcc_of_le (ordered hx)
  have hc : ContinuousOn P (band x) := continuousOn_const.mul (hf.left.mul
    (continuousOn_id.rpow_const fun _ h => Or.inl ((exp_pos _).trans_le h.1).ne'))
  have hd : ContinuousOn (density (dilation f g)) (band x) :=
    hf.continuous.mul (continuousOn_id.rpow_const fun _ h => Or.inl
      ((exp_pos _).trans_le h.1).ne')
  have hi : Continuous W' := (left_smooth w x).continuous_deriv_one.add
    (upper_smooth x).continuous_deriv_one
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := exp (-x)) (b := exp x) (u := mask w x) (v := P) (u' := W')
    (v' := density (dilation f g)) (mask_smooth w x).continuous.continuousOn
    (hu.symm ▸ hc) (fun s _ => mask_deriv w hx s)
    (fun s hs => by
      rw [min_eq_left (ordered hx), max_eq_right (ordered hx)] at hs
      exact weighted_deriv ((exp_pos _).trans hs.1) (hf.deriv s hs))
    (hi.intervalIntegrable _ _) (hd.intervalIntegrable_of_Icc (ordered hx))
  have he : mask w x (exp x) = 0 := by rw [mask, Pi.mul_apply, upper_zero le_rfl, mul_zero]
  have he' : mask w x (exp (-x)) = 0 := by rw [mask, Pi.mul_apply, left_off w le_rfl, zero_mul]
  rw [he, he', zero_mul, zero_mul, sub_zero, zero_sub] at h
  have hl := edge_integrable (left_smooth w x).continuous_deriv_one
    (fun _ => left_band w hx) hf.left
  have hr := edge_integrable (upper_smooth x).continuous_deriv_one
    (fun _ => upper_band hx) hf.left
  have hh : (fun s => W' s * P s) = fun s => 2 *
      (edge (left w x) f s + edge (upper x) f s) := by
    funext s
    unfold W' P edge
    ring
  have hs : ∀ s, W' s * P s ≠ 0 → s ∈ band x := by
    intro s hne
    by_contra hn
    have hl₀ := not_not.mp (mt (left_band (s := s) w hx) hn)
    have hr₀ := not_not.mp (mt (upper_band (s := s) hx) hn)
    exact hne (by unfold W'; rw [hl₀, hr₀, add_zero, zero_mul])
  have hread : w.reading x (dilation f g) = π ^ 2 *
      ∫ s in Ioi (0 : ℝ), mask w x s * density (dilation f g) s := by
    unfold Cutoff.reading mask density left
    simp only [Pi.mul_apply, mul_assoc]
  rw [hread, trim hx (fun _ hn => mask_support w (left_ne_zero_of_mul hn)), h,
    ← trim hx hs, hh, integral_const_mul, integral_add hl hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
