module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a half turn the smaller reflected height cannot have
a strict interior maximum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set

def wave (a b v : ℝ) := a*cos v+b*sin v

variable {a b c u v t : ℝ}

theorem chord_order (hu : u ∈ Ioc (0:ℝ) π) (hv : v ∈ Icc 0 u) :
    sin u*(1-cos v) ≤ sin v*(1-cos u) := by
  have hv' := sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans hu.2)
  have hh := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hv.2)
    (by linarith only [hu.2,hv.1] : u-v ≤ π)
  have hi : sin u ≤ sin v + sin (u-v) := by
    conv_lhs => rw [show u = v+(u-v) by ring,sin_add]
    exact add_le_add (mul_le_of_le_one_right hv' (cos_le_one _))
      (mul_le_of_le_one_left hh (cos_le_one _))
  rw [sin_sub] at hi
  linarith only [hi]

theorem smaller (hu : u ∈ Ioc (0:ℝ) π) (hv : v ∈ Icc 0 u) (hb : 0 ≤ b) :
    wave a b (-v) ≤ max a (wave a b (-u)) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hv.1 hu.2 hv.2
  have hp : 0 < 1-cos u := by
    have hh := cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.2 hu.1
    rw [cos_zero] at hh
    exact sub_pos.mpr hh
  let m := max a (wave a b (-u))
  have h₁ := mul_le_mul_of_nonneg_right (show a ≤ m from le_max_left _ _) (sub_nonneg.mpr hc)
  have h₂ := mul_le_mul_of_nonneg_right (show wave a b (-u) ≤ m from le_max_right _ _)
    (sub_nonneg.mpr (cos_le_one v))
  change wave a b (-v) ≤ m
  apply le_of_mul_le_mul_right _ hp
  rw [wave,cos_neg,sin_neg] at h₂ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (chord_order hu hv) hb]

theorem reflected_le (hu : u ∈ Ioc (0:ℝ) π) (hb : 0 ≤ b) :
    wave a b (-u) ≤ wave a b u := by
  rw [wave,wave,cos_neg,sin_neg]
  linarith only [mul_nonneg hb (sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2)]

theorem extreme (hu : u ∈ Ioc (0:ℝ) π) (hv : v ∈ Icc 0 u) (ht : t ∈ Icc 0 u) :
    min (wave a b (-v)) (wave a b t) ≤ max a (min (wave a b (-u)) (wave a b u)) := by
  rcases le_total 0 b with hb|hb
  · rw [min_eq_left (reflected_le hu hb)]
    exact (min_le_left _ _).trans (smaller hu hv hb)
  have hh (w : ℝ) : wave a (-b) (-w) = wave a b w := by simp [wave]
  have hi : wave a (-b) u = wave a b (-u) := by simp [wave]
  have hj := reflected_le (a := a) hu (neg_nonneg.mpr hb)
  rw [hh,hi] at hj
  rw [min_eq_right hj,← hh t,← hh u]
  exact (min_le_right _ _).trans (smaller hu ht (neg_nonneg.mpr hb))

theorem upper_extreme (hu : u ∈ Ioc (0:ℝ) π) (hv : v ∈ Icc 0 u) (ht : t ∈ Icc 0 u)
    (h₁ : c < wave a b (-v)) (h₂ : c < wave a b t) :
    c < a ∨ c < wave a b (-u) ∧ c < wave a b u := by
  have h := (lt_min h₁ h₂).trans_le (extreme hu hv ht)
  rwa [lt_max_iff,lt_min_iff] at h

theorem lower_extreme (hu : u ∈ Ioc (0:ℝ) π) (hv : v ∈ Icc 0 u) (ht : t ∈ Icc 0 u)
    (h₁ : wave a b (-v) ≤ c) (h₂ : wave a b t ≤ c) :
    a ≤ c ∨ wave a b (-u) ≤ c ∧ wave a b u ≤ c := by
  have hh (w : ℝ) : wave (-a) (-b) w = -wave a b w := by unfold wave; ring
  have h := extreme (a := -a) (b := -b) hu hv ht
  simp only [hh] at h
  have ht' := (le_min (neg_le_neg h₁) (neg_le_neg h₂)).trans h
  rwa [le_max_iff,le_min_iff,neg_le_neg_iff,neg_le_neg_iff,neg_le_neg_iff] at ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
