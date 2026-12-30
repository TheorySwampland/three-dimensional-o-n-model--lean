module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Insert the normalized cap average in either slot of the magnetic
two-point form. The cap is bounded, so the original Schwarz kernel
bound suffices for Fubini. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)

variable {Δ : ℝ} {f p : P → ℝ}

private theorem average_prod (h : Mask f) (s : ℝ) {D : P × P → ℝ} (hd : Integrable D)
    {i : P × P → P} (hi : Measurable i) :
    (∫ a, Sphere.weight 3 a * f a * (∫ x, D x * cap s a (i x))) / capMass s =
      ∫ x, D x * average s f (i x) := by
  have hm : Measurable (fun x : P × P × P => cap s x.1 (i x.2)) := by
    unfold cap Sphere.chord QFTInfra.Foundation.radius
    apply (Real.smoothTransition.contDiff (n := ⊤)).continuous.measurable.comp
    fun_prop
  have hj : Integrable (fun x : P × P × P =>
      Sphere.weight 3 x.1 * f x.1 * D x.2 * cap s x.1 (i x.2)) (volume.prod volume) := by
    refine (h.integrable.mul_prod hd).norm.mono'
      ((h.integrable.mul_prod hd).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs (cap _ _ _),abs_of_nonneg (cap_mem _ _ _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (cap_mem _ _ _).2
  simp_rw [← integral_const_mul,← mul_assoc]
  rw [integral_integral_swap (f := fun a x =>
    Sphere.weight 3 a * f a * D x * cap s a (i x)) hj,← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp_rw [mul_right_comm (Sphere.weight 3 _ * f _) (D x),cap_comm s _ (i x)]
  rw [integral_mul_const,average]
  ring

theorem average_right (h : Mask f) (s : ℝ) (hp : Below Δ p) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    (∫ a, Sphere.weight 3 a * f a * (∫ x, product Δ p (localWeight Δ s a) x)) / capMass s =
      ∫ x, product Δ p (layer Δ s f) x := by
  refine Eq.trans ?_ ((average_prod h s (hp.integrable (Sphere.Probe.below_weight Δ) hΔ)
    measurable_snd).trans ?_)
  · simp only [product,localWeight,mul_assoc]
  · simp only [product,layer,mul_assoc]

theorem average_left (h : Mask f) (s : ℝ) (hp : Below Δ p) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    (∫ a, Sphere.weight 3 a * f a * (∫ x, product Δ (localWeight Δ s a) p x)) / capMass s =
      ∫ x, product Δ (layer Δ s f) p x := by
  refine Eq.trans ?_ ((average_prod h s ((Sphere.Probe.below_weight Δ).integrable hp hΔ)
    measurable_fst).trans ?_)
  · simp only [product,localWeight,mul_assoc,mul_left_comm,mul_comm]
  · simp only [product,layer,mul_assoc,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
