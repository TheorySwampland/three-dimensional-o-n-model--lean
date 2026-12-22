module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Holding

/-! The single absolute-time mark on an ordinary XY bridge. The first
holding interval contributes the decrease in squared radius at the
marked site, and all later visits are counted by the residual insertion.
See `non-gaussianity/clock/active.md`, (2), and `speed/residence.md`, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

/-- The pair insertion divided by two obeys the recursion for the expected
total time spent at `x`, with unnormalized bridge weights. -/
theorem timeSource_step (q : I → ℝ) (hq : 0 ≤ q) (a b x : I) :
    pairSource g q a b x / 2 =
      (if a = b then ∫ t in (0 : ℝ)..q a,
        (q x - Function.update q a t x) * vacuum g (Function.update q a t) else 0) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a,
        ((q x - Function.update q a t x) * source g (Function.update q a t) j b +
          pairSource g (Function.update q a t) j b x / 2) := by
  have hu := continuous_section q a
  have hw : Continuous fun t => q x - Function.update q a t x :=
    continuous_const.sub ((continuous_apply x).comp hu)
  rw [pairSource_step g q hq,first_time g hq,integral_intensity g q a b _ hw,
    add_assoc,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [intervalIntegral.integral_add _ _,mul_add]
  · exact (hw.mul ((continuous_source g j b).comp hu)).intervalIntegrable _ _
  · exact (((continuous_pairSource g j b x).comp hu).div_const 2).intervalIntegrable _ _

/-- The complementary observable propagates by the unmarked recursion,
weighted by the remaining squared radius at the terminal state. -/
theorem remainingSource_step (q : I → ℝ) (hq : 0 ≤ q) (a b x : I) :
    q x * source g q a b - pairSource g q a b x / 2 =
      (if a = b then ∫ t in (0 : ℝ)..q a,
        Function.update q a t x * vacuum g (Function.update q a t) else 0) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a,
        (Function.update q a t x * source g (Function.update q a t) j b -
          pairSource g (Function.update q a t) j b x / 2) := by
  have hu := continuous_section q a
  have hw : Continuous fun t => Function.update q a t x := (continuous_apply x).comp hu
  have hi := continuous_intensity g q a b
  have he : q x * source g q a b -
      (∫ t in (0 : ℝ)..q a, (q x - Function.update q a t x) * intensity g q a b t) =
      ∫ t in (0 : ℝ)..q a, Function.update q a t x * intensity g q a b t := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub _ _,intervalIntegral.integral_const_mul,
      ← source_intensity g hq,sub_sub_cancel]
    · exact ((continuous_const (y := q x)).mul hi).intervalIntegrable _ _
    · exact (hw.mul hi).intervalIntegrable _ _
  rw [pairSource_step g q hq,first_time g hq,← sub_sub,he,integral_intensity g q a b _ hw,
    add_sub_assoc,← Finset.sum_sub_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [intervalIntegral.integral_sub _ _,mul_sub]
  · exact (hw.mul ((continuous_source g j b).comp hu)).intervalIntegrable _ _
  · exact (((continuous_pairSource g j b x).comp hu).div_const 2).intervalIntegrable _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
