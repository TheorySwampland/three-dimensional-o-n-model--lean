module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt

/-! Remove a bounded set of factors only in the numerator. The
normalizer stays fixed when a report also uses the removed private
variables. The two bounds hold simultaneously for every nonnegative
test, including tests with zero reference mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open StatisticalMechanics
open Raw (Tilt Weight)
open Real (exp)

namespace Letter

variable {Λ : Finset Site} {W : Type} [MeasurableSpace W]
    {a b c d L : ℝ} {w : Weight Λ W} [IsProbabilityMeasure w.law]
    {t : Tilt (Pattern 2 Λ × W) a b} {s : Tilt (Pattern 2 Λ × W) c d}

def ratio (w : Weight Λ W) (s : Tilt (Pattern 2 Λ × W) c d)
    (t : Tilt (Pattern 2 Λ × W) a b) :=
  (∫ x, s.factor x ∂w.law) / (∫ x, t.factor x ∂w.law)

theorem ratio_pos : 0 < ratio w s t :=
  div_pos (s.mean_pos w) (t.mean_pos w)

private theorem weighted {f : Pattern 2 Λ × W → ℝ} (hf : Bounded f) :
    Integrable (fun x => s.factor x * f x) w.law :=
  (s.integrable w).mono' (s.measurable.mul hf.measurable).aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (s.positive _).le (hf.lower x))]
      exact mul_le_of_le_one_right (s.positive _).le (hf.upper _))

private theorem average (s : Tilt (Pattern 2 Λ × W) c d)
    (f : Pattern 2 Λ × W → ℝ) :
    (∫ x, f x ∂(s.weight w).law) =
      (∫ x, s.factor x * f x ∂w.law) / (∫ x, s.factor x ∂w.law) := by
  rw [s.law,integral_tilted]
  simp only [Real.exp_log (s.positive _),smul_eq_mul,div_mul_eq_mul_div,integral_div]

theorem omitted {f : Pattern 2 Λ × W → ℝ} (hf : Bounded f)
    (h : ∀ x, t.factor x ≤ L * s.factor x) :
    (∫ x, f x ∂(t.weight w).law) ≤ L * (ratio w s t * ∫ x, f x ∂(s.weight w).law) := by
  rw [average t,average s,ratio,div_mul_eq_mul_div (∫ x, s.factor x ∂w.law),
    mul_div_cancel₀ _ (s.mean_pos w).ne',← mul_div_assoc,← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono (weighted hf)
    ((weighted hf).const_mul _) (fun x => ?_)) (t.mean_pos w).le
  exact (mul_le_mul_of_nonneg_right (h x) (hf.lower x)).trans_eq (mul_assoc ..)

theorem inserted {f : Pattern 2 Λ × W → ℝ} (hf : Bounded f)
    (h : ∀ x, s.factor x ≤ L * t.factor x) :
    ratio w s t * (∫ x, f x ∂(s.weight w).law) ≤ L * ∫ x, f x ∂(t.weight w).law := by
  rw [average t,average s,ratio,div_mul_eq_mul_div (∫ x, s.factor x ∂w.law),
    mul_div_cancel₀ _ (s.mean_pos w).ne',← mul_div_assoc,← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono (weighted hf)
    ((weighted hf).const_mul _) (fun x => ?_)) (t.mean_pos w).le
  exact (mul_le_mul_of_nonneg_right (h x) (hf.lower x)).trans_eq (mul_assoc ..)

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
