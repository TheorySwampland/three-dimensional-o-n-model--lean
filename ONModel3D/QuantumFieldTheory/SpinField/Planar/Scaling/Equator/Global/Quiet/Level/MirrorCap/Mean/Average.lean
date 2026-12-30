module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Tilt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! Normalized averages of bounded functions over smooth spherical
caps. Each average is taken against the same finite spherical volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)

abbrev P := Point 2

structure Mask (f : P → ℝ) : Prop where
  continuous : Continuous f
  range : ∀ x, f x ∈ Icc 0 1

variable {f : P → ℝ} {s Δ : ℝ}

def average (s : ℝ) (f : P → ℝ) (x : P) : ℝ :=
  (∫ a, Sphere.weight 3 a * f a * cap s x a) / capMass s

theorem base_integrable : Integrable (Sphere.weight 3) :=
  weight_integrable (by norm_num : (3/2:ℝ) < 3)

theorem cap_joint (s : ℝ) : Measurable (fun p : P × P => cap s p.1 p.2) := by
  unfold cap Sphere.chord QFTInfra.Foundation.radius
  apply (Real.smoothTransition.contDiff (n := ⊤)).continuous.measurable.comp
  fun_prop

theorem Mask.integrable (h : Mask f) :
    Integrable fun a => Sphere.weight 3 a * f a := by
  refine base_integrable.mono' (((smooth_weight 3).continuous.mul h.continuous).aestronglyMeasurable)
    (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos _ _).le (h.range a).1)]
  exact mul_le_of_le_one_right (weight_pos _ _).le (h.range a).2

theorem Mask.cap_integrable (h : Mask f) (s : ℝ) (x : P) :
    Integrable fun a => Sphere.weight 3 a * f a * cap s x a := by
  refine h.integrable.norm.mono' (h.integrable.aestronglyMeasurable.mul
    (Sphere.smooth_cap s x).continuous.aestronglyMeasurable) (.of_forall fun a => ?_)
  rw [norm_mul,Real.norm_eq_abs (cap _ _ _),abs_of_nonneg (cap_mem s x a).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (cap_mem s x a).2

theorem unit_cap_integrable (s : ℝ) (x : P) : Integrable fun a => Sphere.weight 3 a * cap s x a := by
  simpa only [mul_one] using
    (Mask.cap_integrable (f := fun _ => 1) ⟨continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩ s x)

theorem Mask.average_mem (h : Mask f) (hs : 0 < s) (x : P) :
    average s f x ∈ Icc 0 1 := by
  rw [average,mem_Icc,div_le_one (capMass_pos hs)]
  refine ⟨div_nonneg (integral_nonneg fun a =>
    mul_nonneg (mul_nonneg (weight_pos _ _).le (h.range a).1) (cap_mem _ _ _).1)
    (capMass_pos hs).le,?_⟩
  rw [← capMass_eq s x]
  exact integral_mono (h.cap_integrable _ _) (unit_cap_integrable _ _) fun a =>
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (weight_pos _ _).le (h.range a).2)
      (cap_mem _ _ _).1

theorem Mask.average_measurable (h : Mask f) (s : ℝ) : Measurable (average s f) := by
  let g (p : P × P) := Sphere.weight 3 p.2 * f p.2 * cap s p.1 p.2
  have hg : StronglyMeasurable g :=
    (((((smooth_weight 3).continuous.mul h.continuous).measurable.comp measurable_snd).mul
      (cap_joint s))).stronglyMeasurable
  exact (hg.integral_prod_right'.measurable).div_const _

def layer (Δ s : ℝ) (f : P → ℝ) (x : P) := Sphere.weight (3-Δ) x * average s f x

theorem Mask.layer (h : Mask f) (hs : 0 < s) : Below Δ (layer Δ s f) :=
  ⟨(smooth_weight _).continuous.measurable.mul (h.average_measurable _),fun x =>
    ⟨mul_nonneg (weight_pos _ _).le (h.average_mem hs x).1,
      mul_le_of_le_one_right (weight_pos _ _).le (h.average_mem hs x).2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
