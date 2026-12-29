module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Flux
import UniqueCFT.Selection.PotentialBump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single unit test identifies the level of the raw profile.
Its oscillation controls the discrepancy from the original test.
The corrected test is used only against the smoothed reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter Set Real MeasureTheory StatisticalMechanics
open scoped Topology
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Loop.Time Loop.Time.Recovery
open Window (aperture table ReadingLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z γ q : ℝ} {t : ℕ → ℝ}

private theorem unit {φ f : ℝ → ℝ} {D E : ℝ}
    (hφ : Continuous φ) (hm : (∫ s in (-1:ℝ)..1, φ s) = 1)
    (hD : 0 ≤ D) (hd : ∀ s ∈ Icc (-1:ℝ) 1, |φ s| ≤ D)
    (hi : IntervalIntegrable f volume (-1) 1)
    (he : ∀ s ∈ Icc (-1:ℝ) 1, |f s - q| ≤ E) :
    |(∫ s in (-1:ℝ)..1, φ s * f s) - q| ≤ 2*D*E := by
  have hu : (-1:ℝ) ≤ 1 := by norm_num
  have hh : (∫ s in (-1:ℝ)..1, φ s * f s) - q =
      ∫ s in (-1:ℝ)..1, φ s * (f s-q) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hi.continuousOn_mul hφ.continuousOn)
      ((hφ.intervalIntegrable _ _).mul_const q),intervalIntegral.integral_mul_const,hm,one_mul]
  rw [hh,intervalIntegral.integral_of_le hu,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := D*E) measure_Ioc_lt_top ?_).trans_eq ?_
  · intro s hs
    rw [Real.norm_eq_abs,abs_mul]
    have hv := Ioc_subset_Icc_self hs
    exact mul_le_mul (hd s hv) (he s hv) (abs_nonneg _) hD
  rw [Real.volume_real_Ioc_of_le hu]
  ring

theorem raw_profile (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t)
    (hq : ReadingLimit (table (potential (entropy ν) α p) z) t 0 q) (A : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ u : ℝ, |u| ≤ A →
      |profile (entropy ν) p (t i+u,aperture z j) - q| ≤ K * exp (-(γ/3)*j) := by
  obtain ⟨q',C,hC,hc⟩ := h.level
  have he : q = q' := by
    apply hq.unique
    intro ε hε
    have hl := h.rate.const_mul C
    rw [mul_zero] at hl
    filter_upwards [hc 0,hl.eventually_lt_const hε] with j hj hj'
    exact hj.mono fun i hi => (hi 0 (abs_zero.trans_le le_rfl)).trans_lt hj'
  subst q'
  obtain ⟨φ,hφ,_,_,_,_⟩ := TimeTest.exists_small zero_lt_one
  obtain ⟨D,hD,hd⟩ := correction h.alpha hφ
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.smooth.continuous.continuousOn
  have hb (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : |φ s| ≤ |B| := by
    rw [← Real.norm_eq_abs]
    exact (hB s hs).trans (le_abs_self _)
  have hd' (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : |correctedTest α φ s| ≤ D := by
    simpa using hd 1 ⟨zero_lt_one,le_rfl⟩ s hs
  obtain ⟨L,hL,hl⟩ := oscillation hν h (max A 1) (zero_le_one.trans (le_max_right ..))
  refine ⟨2*|B| * L + 2*D*C,by positivity,?_⟩
  filter_upwards [hc 1,hl] with j hj hj'
  let x := aperture z j
  let f := fun y => profile (entropy ν) p (y,x)
  have hm : Measurable f := profile_measurable (Plane.strip hν) h.power.1 x
  have hw : Weighted α f 0 := profile_weighted hν h.alpha h.power.1 (h.aperture_small j)
  have hf := continuous_smooth h.alpha hm hw
  have hδ : exp (-γ*j) ≤ exp (-(γ/3)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [h.gamma]) (Nat.cast_nonneg _))
  filter_upwards [hj,hj'] with i hi hi' u hu
  have hr : IntervalIntegrable (fun s => f (t i+s)) volume (-1) 1 := by
    simpa only [add_sub_cancel_left] using
      (integral_of_weighted h.alpha hw (t i+ -1) (t i+1)).comp_add_left (t i)
  have hs : IntervalIntegrable (fun s => smooth α f (t i+s)) volume (-1) 1 :=
    (hf.comp (continuous_const.add continuous_id')).intervalIntegrable _ _
  have h₁ := unit (q := f (t i+u)) hφ.smooth.continuous hφ.mass (abs_nonneg _) hb hr
    (fun s hs => hi' s u ((abs_le.mpr hs).trans (le_max_right ..)) (hu.trans (le_max_left ..)))
  have h₂ := unit (q := q) (hφ.continuous_corrected α) (hφ.mass_corrected α) hD.le hd' hs
    (fun s hs => (hi s (abs_le.mpr hs)).trans (mul_le_mul_of_nonneg_left hδ hC))
  have htest := scaled h.alpha zero_lt_one hm (hw.all h.alpha hm (t i)) hφ
  simp only [mul_one,one_mul] at htest
  rw [htest,abs_sub_comm] at h₁
  rw [add_mul,mul_assoc (2*|B|),mul_assoc (2*D)]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
