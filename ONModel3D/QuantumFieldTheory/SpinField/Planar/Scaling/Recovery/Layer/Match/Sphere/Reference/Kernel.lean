module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At separation eight divided by the reading radius, the two test
supports are disjoint. The Euclidean distance between any two points
in them is at most eighteen divided by that same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical Critical.Interaction QFTInfra.Foundation Scaling
open Collision Collision.Ring
open Stress.Multiple.Expansion.Window (placeTest placeTest_image)
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {ψ : RealTest} {Δ : ℝ}

theorem translated_test (Δ : ℝ) (q : Point 2) (ψ : RealTest) (y : Point 2) :
    placeTest Δ unit q ψ y = ψ (y-q) := by
  have ht := placeTest_image Δ unit q ψ (y-q)
  simpa only [unit,one_smul,sub_add_cancel,Real.one_rpow,one_mul] using ht

theorem magnetic_kernel (hψ : Pack.Probe μ ψ) (hΔ : 0 ≤ Δ)
    {s : Spacing} (hs : s.val ≤ 1) {q : Point 2} (hq : ‖q‖ = 8 / s.val)
    {x y : Point 2} (hx : ψ x ≠ 0) (hy : ψ (y-q) ≠ 0) :
    (18 : ℝ) ^ (-2 * Δ) * s.val ^ (2 * Δ) ≤ powerKernel Δ x y := by
  have hx' : ‖x‖ < 1/4 := lt_of_not_ge (mt (hψ.margin x) hx)
  have hy' : ‖y-q‖ < 1/4 := lt_of_not_ge (mt (hψ.margin (y-q)) hy)
  have he : 1 ≤ 1 / s.val := (one_le_div s.property).mpr hs
  rw [div_eq_mul_inv,one_mul] at he
  rw [div_eq_mul_inv] at hq
  have hu := norm_sub_le x y
  have h₁ := norm_sub_le (y-q) y
  have h₂ := norm_sub_le q (q-y)
  rw [sub_sub_cancel, hq,norm_sub_rev q y] at h₂
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,hq] at h₁
  have hn : x - y ≠ 0 := by
    intro hz
    rw [← sub_eq_zero.mp hz] at hy' h₁
    linarith only [he,h₁,hx',hy']
  have hb : Critical.Interaction.radius (x-y) ≤ 18 / s.val := by
    rw [div_eq_mul_inv]
    linarith only [he,hx',hy',h₂,hu,radius_le_two_norm (x-y)]
  have h := Real.rpow_le_rpow_of_nonpos (radius_pos hn) hb
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) hΔ)
  rw [Real.div_rpow (by norm_num) s.property.le,neg_mul,Real.rpow_neg s.property.le,
    div_inv_eq_mul] at h
  simpa only [powerKernel,neg_mul] using h

theorem magnetic_integral (hψ : Pack.Probe μ ψ) (hΔ : 0 ≤ Δ)
    {s : Spacing} (hs : s.val ≤ 1) {q : Point 2} (hq : ‖q‖ = 8 / s.val)
    (hi : Integrable (fun z : Point 2 × Point 2 =>
      powerKernel Δ z.1 z.2 * ψ z.1 * placeTest Δ unit q ψ z.2)) :
    (18 : ℝ) ^ (-2 * Δ) * s.val ^ (2 * Δ) * ((∫ x, ψ x) * ∫ x, ψ x) ≤
      ∫ z : Point 2 × Point 2, powerKernel Δ z.1 z.2 * ψ z.1 * placeTest Δ unit q ψ z.2 := by
  let g := placeTest Δ unit q ψ
  have he : (∫ x, g x) = ∫ x, ψ x := by
    simp only [g,translated_test,integral_sub_right_eq_self]
  have hi' := ((ψ.integrable (μ := volume)).mul_prod (g.integrable (μ := volume))).const_mul
    ((18 : ℝ) ^ (-2 * Δ) * s.val ^ (2 * Δ))
  rw [← show (∫ x, ψ x) * (∫ x, g x) = (∫ x, ψ x) * (∫ x, ψ x) from by rw [he],
    ← integral_prod_mul,← integral_const_mul]
  refine integral_mono hi' hi fun z => ?_
  change _ * (ψ z.1 * placeTest Δ unit q ψ z.2) ≤ _
  rw [translated_test,mul_assoc (powerKernel Δ _ _)]
  by_cases hx : ψ z.1 = 0
  · simp [hx]
  by_cases hy : ψ (z.2-q) = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (magnetic_kernel hψ hΔ hs hq hx hy)
    (mul_nonneg (hψ.nonneg _) (hψ.nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
