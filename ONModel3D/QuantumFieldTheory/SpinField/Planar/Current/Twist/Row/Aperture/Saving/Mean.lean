module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading

/-! Pass the weighted square inequality to a whole endpoint window.
The reverse constant is selected first, so the inner radius can be
chosen at an accuracy depending on this constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal

variable {N j : ℕ} {E : Type} [Fintype E] (g : Bridge.Graph (Cell N) E)
    {D H : Cell N → Prop} {T : Test (Cell N)} {x y : Cell N}
    {ν : State} {V : Contact.Annulus} {t ε C A : ℝ}

theorem mean_weighted
    (hT : MeasurableSet {z : (Cell N → ℝ) × (Cell N → ℝ) × (Cell N → ℝ) |
      T z.1 z.2.1 z.2.2}) (ht : 0 ≤ t) :
    ENNReal.ofReal (2*t) * mean ν V N j x.val y.val (common g D H T x y) ≤
    ENNReal.ofReal (t^2) * mean ν V N j x.val y.val (forward g D x y) +
      mean ν V N j x.val y.val (backward g D H T x y) := by
  unfold mean
  rw [mul_left_comm,mul_left_comm (ENNReal.ofReal (t^2)),← mul_add]
  apply mul_le_mul_right
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun W _ =>
    common_weighted g hT _ _ _ _ U W ht

private theorem combine {f b c : ℝ≥0∞}
    (hh : ENNReal.ofReal (2*t) * c ≤ ENNReal.ofReal (t^2) * f + b)
    (ht : 0 < t) (he : 0 < ε)
    (hf : f ≤ ENNReal.ofReal (ε / t * A^2))
    (hb : b ≤ ENNReal.ofReal (t * ε * A^2)) :
    c ≤ ENNReal.ofReal (ε * A^2) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (show 0 < 2*t by positivity)).ne'
    ENNReal.ofReal_ne_top).mp
  refine (hh.trans (add_le_add (mul_le_mul_right hf _) hb)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem mean_common
    (hT : MeasurableSet {z : (Cell N → ℝ) × (Cell N → ℝ) × (Cell N → ℝ) |
      T z.1 z.2.1 z.2.2}) (he : 0 < ε) (hC : 0 < C)
    (hf : mean ν V N j x.val y.val (forward g D x y) ≤ ENNReal.ofReal (ε / (C / ε) * A^2))
    (hb : mean ν V N j x.val y.val (backward g D H T x y) ≤ ENNReal.ofReal (C * A^2)) :
    mean ν V N j x.val y.val (common g D H T x y) ≤ ENNReal.ofReal (ε * A^2) := by
  have ht := div_pos hC he
  exact combine (mean_weighted g hT ht.le) ht he hf (by rw [div_mul_cancel₀ _ he.ne']; exact hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
