module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus
import Mathlib.Tactic.Linarith

/-! The parent cube splits into the gap and the exact affine images of all child cubes. Work with the original Lebesgue measure at every level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total

open MeasureTheory Network Network.Flow Set
open QFTInfra.Foundation (Point)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Placement (Layout)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u v : ℝ} {k : ℕ}
    (L : Layout F u u k) (f : Point 2 → ℝ)

def ball (L : Layout F u u k) (v : ℝ) (i : Fin k) :=
  Metric.ball (L.center i) ((L.scale i).val*v)

def Fits (L : Layout F u u k) (v : ℝ) :=
  ∀ i, ‖L.center i‖ + (L.scale i).val*v ≤ v

theorem ball_subset (hf : Fits L v) (i : Fin k) :
    ball L v i ⊆ cube v := by
  intro x hx
  rw [mem_cube]
  have h := Metric.mem_ball.mp hx
  rw [dist_eq_norm] at h
  exact (norm_le_norm_sub_add x (L.center i)).trans_lt (by linarith only [h,hf i])

theorem disjoint (hv : v ≤ u) {i j : Fin k} (h : i ≠ j) :
    Disjoint (ball L v i) (ball L v j) := by
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have ha := Metric.mem_ball.mp hi
  have hb := Metric.mem_ball.mp hj
  rw [dist_eq_norm] at ha hb
  have ht := norm_sub_le (x-L.center j) (x-L.center i)
  rw [sub_sub_sub_cancel_left] at ht
  linarith only [ha,hb,L.apart i j h,ht,mul_le_mul_of_nonneg_left hv (L.scale i).property.le,
    mul_le_mul_of_nonneg_left hv (L.scale j).property.le]

theorem transform (c : Point 2) (a : Spacing) (v : ℝ) :
    (∫ z in Metric.ball c (a.val*v), f z) =
      ∫ y in cube v, a.val^3 * f (c + a.val • y) := by
  rw [← integral_indicator measurableSet_ball,integral_shift_scale _ c a.property,
    smul_eq_mul,integral_const_mul,← integral_indicator (show MeasurableSet (cube v) from measurableSet_ball)]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun y => ?_))
  have he : c + a.val • y ∈ Metric.ball c (a.val*v) ↔ y ∈ cube v := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg a.property.le,
      mul_lt_mul_iff_right₀ a.property,mem_cube]
  dsimp only
  by_cases h : y ∈ cube v
  · rw [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem (he.not.mpr h),Set.indicator_of_notMem h]

theorem split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Point 2 → E} (hv : v ≤ u) (hc : Fits L v) (hg : IntegrableOn g (cube v)) :
    (∫ x in cube v, g x) = (∫ x in core v L, g x) +
      ∑ i, ∫ y in ball L v i, g y := by
  let T := ⋃ i, ball L v i
  have hs : T ⊆ cube v := iUnion_subset (ball_subset L hc)
  have hm : MeasurableSet T := MeasurableSet.iUnion fun _ => measurableSet_ball
  have ht : (∫ z in T, g z) = ∑ i, ∫ z in ball L v i, g z := by
    rw [show T = ⋃ i ∈ Finset.univ, ball L v i by simp [T]]
    exact integral_biUnion_finset _ (fun _ _ => measurableSet_ball)
      (fun _ _ _ _ hij => disjoint L hv hij)
      (fun i _ => hg.mono_set (ball_subset L hc i))
  have he : (∫ z in core v L, g z) = (∫ z in cube v, g z) - ∫ z in T, g z :=
    setIntegral_sdiff hm hg hs
  rw [he,ht]
  rw [sub_add_cancel]

theorem partition (hv : v ≤ u) (hc : Fits L v) (hf : IntegrableOn f (cube v)) :
    (∫ x in cube v, f x) = (∫ x in core v L, f x) +
      ∑ i, ∫ y in cube v, (L.scale i).val^3 * f (L.center i + (L.scale i).val • y) := by
  rw [split L hv hc hf]
  simp only [ball,transform]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end
