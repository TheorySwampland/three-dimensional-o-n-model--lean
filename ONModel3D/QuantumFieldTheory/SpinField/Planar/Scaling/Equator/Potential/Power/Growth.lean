module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.Tactic.Linarith

/-! A logarithmic bound for the angular mean, with a separate
first-angle cost at the later of the two times. The latter cost
only needs to be bounded eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- For each label separation the extra cost is allowed to depend
on the later time. Its eventual bound is independent of the angle. -/
def Growth (M : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℝ → ℝ, (∃ D, ∀ᶠ s in atTop, d s ≤ D) ∧
    ∀ u ∈ Ioc 0 B, ∀ x y, |x - y| ≤ L →
      |M u x y| ≤ C * (1 + |Real.log u|) + d (max x y)

variable {M : ℝ → ℝ → ℝ → ℝ} {B p b A : ℝ}

/-- The untruncated power average is exactly the prescribed integral
of the two-shoulder mean. -/
theorem mixture_eq (hp : 0 < p) (b x y : ℝ) :
    mixture M (law p) b x y = ∫ z in (0 : ℝ)..1, p * z ^ (p - 1) * M (b * z) x y := by
  rw [mixture, integral hp, intervalIntegral.integral_of_le zero_le_one]
  rfl

private theorem weight (hp : 0 < p) (b C D : ℝ) :
    Integrable (fun z => C * (1 + |Real.log b| + |Real.log z|) + D) (law p) := by
  let _ := probability hp
  exact (((integrable_const _).add (log_moment hp)).const_mul C).add (integrable_const D)

private theorem majorant {z C D : ℝ} (hb : 0 < b) (hz : 0 < z) (hc : 0 ≤ C) :
    C * (1 + |Real.log (b * z)|) + D ≤ C * (1 + |Real.log b| + |Real.log z|) + D := by
  rw [Real.log_mul hb.ne' hz.ne', add_assoc 1]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_add_le _ _)) hc) le_rfl

theorem Growth.integrable (h : Growth M B) (hp : 0 < p)
    (hm : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2))
    (hb : b ∈ Ioc 0 B) (x y : ℝ) :
    Integrable (fun z => M (b * z) x y) (law p) := by
  obtain ⟨C, hc, d, _, he⟩ := h |x-y| (abs_nonneg _)
  have hmeas : Measurable (fun z => M (b * z) x y) :=
    hm.comp (show Measurable (fun z : ℝ => ((x, y), b * z)) from
      measurable_const.prodMk (measurable_const.mul measurable_id))
  refine (weight hp b C (d (max x y))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [support p] with z hz
  rw [Real.norm_eq_abs]
  exact (he _ ⟨mul_pos hb.1 hz.1, (mul_le_of_le_one_right hb.1.le hz.2).trans hb.2⟩
    x y le_rfl).trans (majorant hb.1 hz.1 hc)

/-- A common integrable envelope controls both the original aperture
and its entire inner average. The time threshold may depend on the window. -/
theorem Growth.window (h : Growth M B) (hp : 0 < p) (hb : b ∈ Ioc 0 B) (A : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g (law p) ∧ ∀ᶠ t in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |M b (t + x) (t + y)| ≤ g 1 ∧
      ∀ᵐ z ∂law p, |M (b * z) (t + x) (t + y)| ≤ g z := by
  obtain ⟨C, hc, d, ⟨D, hd⟩, he⟩ := h (|A| + |A|) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  obtain ⟨N, hn⟩ := eventually_atTop.mp hd
  refine ⟨_, weight hp b C D, ?_⟩
  filter_upwards [eventually_ge_atTop (N + A)] with t ht x y hx hy
  have hs : |t + x - (t + y)| ≤ |A| + |A| := by
    rw [add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (add_le_add (hx.trans (le_abs_self _)) (hy.trans (le_abs_self _)))
  have hh := hn (max (t + x) (t + y))
    (le_max_of_le_left (by linarith only [ht, (abs_le.mp hx).1]))
  have hu (u : ℝ) (hu : u ∈ Ioc 0 B) : |M u (t + x) (t + y)| ≤ C * (1 + |Real.log u|) + D :=
    (he u hu _ _ hs).trans (add_le_add le_rfl hh)
  constructor
  · simpa only [Real.log_one, abs_zero, add_zero] using hu b hb
  · filter_upwards [support p] with z hz
    exact (hu _ ⟨mul_pos hb.1 hz.1, (mul_le_of_le_one_right hb.1.le hz.2).trans hb.2⟩).trans
      (majorant hb.1 hz.1 hc)

theorem Growth.inner (h : Growth M B) (hp : 0 < p)
    (hm : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2)) :
    Inner M (law p) B := by
  let _ := probability hp
  refine ⟨support p, fun _ hb => h.integrable hp hm hb, ?_⟩
  intro b hb A
  obtain ⟨g, hg, hd⟩ := h.window hp hb A
  refine ⟨_, (integrable_const (g 1)).add hg, ?_⟩
  filter_upwards [hd] with t ht x y hx hy
  obtain ⟨hu, hv⟩ := ht x y hx hy
  filter_upwards [hv] with z hz
  exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add hu hz))

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
