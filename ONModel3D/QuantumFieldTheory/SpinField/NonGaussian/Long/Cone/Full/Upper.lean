module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Value

/-! Bound the reading at the short leg window at one centre. A mark next to the short leg costs the small value of its potential on the distant shells, and all other terms reduce to the readings at the terminal window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {h₀ k : Measure Space} {ω κ ζ φ f g : Space → ℝ} {l J j m C r s : ℝ} {p : Space}

theorem centre_mono [IsFiniteMeasure k] (hf : Window f r) (hg : Window g s) (h : ∀ x, f x ≤ g x) (p : Space) :
    at_centre k p f ≤ at_centre k p g :=
  integral_mono ((hf.moved (p := p) le_rfl le_rfl).integrable_measure k)
    ((hg.moved (p := p) le_rfl le_rfl).integrable_measure k) fun x => h (x-p)

theorem centre_scale (k : Measure Space) (p : Space) (c : ℝ) (f : Space → ℝ) :
    at_centre k p (fun x => c * f x) = c * at_centre k p f := integral_const_mul ..

theorem centre_nonneg (h : ∀ x, 0 ≤ f x) (p : Space) : 0 ≤ at_centre k p f := integral_nonneg fun _ => h _

namespace Core

/-- A continuous nonnegative factor keeps a window. -/
theorem times (hφ : Window φ r) (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) : Window (fun x => φ x * g x) r :=
  ⟨hφ.continuous.mul hc,fun x => mul_nonneg (hφ.nonneg x) (hn x),fun x hx => by rw [hφ.outside x hx,zero_mul]⟩

theorem chained_continuous (h : Core U) (hφ : Window φ r) (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    Continuous (chained U φ g) := h.pot_continuous (times hφ hc hn)

theorem chained_nonneg (h : Core U) (hφ : Window φ r) (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) (x : Space) :
    0 ≤ chained U φ g x := h.pot_nonneg (times hφ hc hn).nonneg x

theorem chained_mono (h : Core U) (hφ : Window φ r) (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hc' : Continuous g) (hn' : ∀ x, 0 ≤ g x) (hh : ∀ x, φ x ≠ 0 → f x ≤ g x) (x : Space) :
    chained U φ f x ≤ chained U φ g x := by
  refine h.pot_mono (times hφ hc hn) (times hφ hc' hn') (fun y => ?_) x
  by_cases h0 : φ y = 0
  · rw [h0,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (hh y h0) (hφ.nonneg y)

theorem chained_le (h : Core U) (hφ : Window φ r) (hc : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hh : ∀ x, φ x ≠ 0 → g x ≤ C) (x : Space) : chained U φ g x ≤ C * pot U φ x :=
  h.pot_bound hφ (times hφ hc hn) hh x

theorem le_chained (h : Core U) (hφ : Window φ r) (hc : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hh : ∀ x, φ x ≠ 0 → C ≤ g x) (x : Space) : C * pot U φ x ≤ chained U φ g x :=
  h.pot_lower hφ (times hφ hc hn) hh x

theorem upper_value (h : Core U) [IsFiniteMeasure k] (hω : Window ω 1) (hζ : Window ζ 1) (hκ : Window κ 1)
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hJ : ∀ y, ω y ≠ 0 → pot U κ y ≤ J)
    (hj : ∀ y, ω y ≠ 0 → j ≤ pot U κ y) (hs : ∀ y, ζ y ≠ 0 → pot U κ y ≤ m)
    (hb : ∀ y, ‖y‖ ≤ 1 → pot U ζ y ≤ C) (l : ℝ) (p : Space) :
    upperRead (target h₀ k U) l (shift p ω) (shift p κ) (shift p ζ) ≤
      (Real.exp (-(l/2))+4)*(J*at_centre k p ω) - 8*(j*at_centre k p (fun x => ζ x * pot U ω x)) +
        8*(m*C^2*at_centre k p ω + m*C*at_centre k p (fun x => ζ x * pot U ω x) +
          J*at_centre k p (fun x => ζ x * chained U ζ (pot U ω) x)) := by
  have hκc := h.pot_continuous hκ
  have hκn := h.pot_nonneg hκ.nonneg
  have hωc := h.pot_continuous hω
  have hωn := h.pot_nonneg hω.nonneg
  have in_ball {φ : Space → ℝ} (hφ : Window φ 1) {y : Space} (hy : φ y ≠ 0) : ‖y‖ ≤ 1 := by
    by_contra! hn
    exact hy (hφ.outside y hn)
  have hzc := h.chained_continuous hζ hκc hκn
  have hzn := h.chained_nonneg hζ hκc hκn
  have h₁ (y : Space) (hy : ‖y‖ ≤ 1) : chained U ζ (pot U κ) y ≤ m*C :=
    (h.chained_le hζ hκc hκn hs y).trans (mul_le_mul_of_nonneg_left (hb y hy) hm)
  have e₁ : at_centre k p (fun x => ω x * pot U κ x) ≤ J*at_centre k p ω := by
    rw [← centre_scale]
    refine centre_mono (times hω hκc hκn) (r := 1) (s := 1) ?_ (fun x => ?_) p
    · refine ⟨continuous_const.mul hω.continuous,fun x => ?_,fun x hx => by rw [hω.outside x hx,mul_zero]⟩
      by_cases h0 : ω x = 0
      · rw [h0,mul_zero]
      · exact mul_nonneg ((hκn x).trans (hJ x h0)) (hω.nonneg x)
    by_cases h0 : ω x = 0
    · rw [h0,zero_mul,mul_zero]
    · exact (mul_le_mul_of_nonneg_left (hJ x h0) (hω.nonneg x)).trans_eq (mul_comm ..)
  have hoc := h.chained_continuous hω hκc hκn
  have hon := h.chained_nonneg hω hκc hκn
  have e₂ : j*at_centre k p (fun x => ζ x * pot U ω x) ≤ at_centre k p (fun x => ζ x * chained U ω (pot U κ) x) := by
    rw [← centre_scale]
    refine integral_mono ?_ (((times hζ hoc hon).moved (p := p) le_rfl le_rfl).integrable_measure k) fun x => ?_
    · exact (((times hζ hωc hωn).moved (p := p) le_rfl le_rfl).integrable_measure k).const_mul j
    · change j * (ζ (x-p) * pot U ω (x-p)) ≤ ζ (x-p) * _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.le_chained hω hκc hκn hj _) (hζ.nonneg _)
  have e₃ : 0 ≤ at_centre k p (fun x => ω x * chained U ζ (pot U κ) x) :=
    centre_nonneg (fun x => mul_nonneg (hω.nonneg x) (hzn x)) p
  have e₄ : at_centre k p (fun x => ω x * chained U ζ (chained U ζ (pot U κ)) x) ≤ m*C^2*at_centre k p ω := by
    rw [← centre_scale]
    refine centre_mono (times hω (h.chained_continuous hζ hzc hzn) (h.chained_nonneg hζ hzc hzn))
      (hω.mul_const (by positivity)) (fun x => ?_) p
    by_cases h0 : ω x = 0
    · rw [h0,zero_mul,mul_zero]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hω.nonneg x)
    refine (h.chained_le hζ hzc hzn (fun y hy => h₁ y (in_ball hζ hy)) x).trans ?_
    exact (mul_le_mul_of_nonneg_left (hb x (in_ball hω h0)) (mul_nonneg hm hC)).trans_eq (by ring)
  have e₅ : at_centre k p (fun x => ζ x * chained U ω (chained U ζ (pot U κ)) x) ≤
      m*C*at_centre k p (fun x => ζ x * pot U ω x) := by
    rw [← centre_scale]
    refine centre_mono (times hζ (h.chained_continuous hω hzc hzn) (h.chained_nonneg hω hzc hzn))
      ((times hζ hωc hωn).mul_const (mul_nonneg hm hC)) (fun x => ?_) p
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.chained_le hω hzc hzn (fun y hy => h₁ y (in_ball hω hy)) x) (hζ.nonneg x)
  have e₆ : at_centre k p (fun x => ζ x * chained U ζ (chained U ω (pot U κ)) x) ≤
      J*at_centre k p (fun x => ζ x * chained U ζ (pot U ω) x) := by
    rw [← centre_scale]
    refine integral_mono (((times hζ (h.chained_continuous hζ hoc hon) (h.chained_nonneg hζ hoc hon)).moved
      (p := p) le_rfl le_rfl).integrable_measure k) ((((times hζ (h.chained_continuous hζ hωc hωn)
        (h.chained_nonneg hζ hωc hωn)).moved (p := p) le_rfl le_rfl).integrable_measure k).const_mul J)
          fun x => ?_
    change ζ (x-p) * _ ≤ J * (ζ (x-p) * _)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hζ.nonneg _)
    change pot U (fun y => ζ y * chained U ω (pot U κ) y) (x-p) ≤
      J * pot U (fun y => ζ y * pot U ω y) (x-p)
    rw [← pot_scale]
    refine integral_mono (h.integrand (times hζ hoc hon) _) ?_ fun y => ?_
    · exact ((h.integrand (times hζ hωc hωn) (x-p)).const_mul J).congr (.of_forall fun y => mul_left_comm ..)
    · refine mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
      change ζ y * chained U ω (pot U κ) y ≤ J * (ζ y * pot U ω y)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h.chained_le hω hκc hκn hJ y) (hζ.nonneg y)
  rw [upperRead,target_one,target_two,target_three]
  have hE := Real.exp_pos (-(l/2))
  have h₂ := mul_le_mul_of_nonneg_left e₁ (show 0 ≤ Real.exp (-(l/2))+4 by positivity)
  linarith only [h₂,e₂,e₃,e₄,e₅,e₆]

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
