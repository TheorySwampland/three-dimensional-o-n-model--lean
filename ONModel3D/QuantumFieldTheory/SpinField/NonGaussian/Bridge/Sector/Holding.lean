module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Step
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Density of the first holding interval of the finite ordinary bridge.
The time mark at the first vertex is integrated on this interval before
the bridge continues. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open MeasureTheory

variable {I E : Type} [DecidableEq I]

theorem continuous_section (q : I → ℝ) (a : I) :
    Continuous fun t => Function.update q a t :=
  (continuous_update (A := fun _ : I => ℝ) a).comp (continuous_const.prodMk continuous_id)

theorem update_nonneg {q : I → ℝ} (hq : 0 ≤ q) (a : I) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Function.update q a t := by
  intro i
  by_cases h : i = a
  · subst i
    rw [Function.update_self]
    exact ht
  · rw [Function.update_of_ne h]
    exact hq i

variable [Fintype I] [Fintype E] (g : Graph I E)

/-- Density with respect to the time left at the first site. -/
def intensity (q : I → ℝ) (a b : I) (t : ℝ) : ℝ :=
  (if a = b then vacuum g (Function.update q a t) else 0) +
    ∑ j, g.jump a j * source g (Function.update q a t) j b

theorem continuous_intensity (q : I → ℝ) (a b : I) :
    Continuous (intensity g q a b) := by
  unfold intensity
  refine Continuous.add ?_ (continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_source g j b).comp (continuous_section q a)))
  by_cases h : a = b
  · simp only [h,ite_true]
    exact (continuous_vacuum g).comp (continuous_section q b)
  · simp only [h,ite_false]
    exact continuous_const

theorem integral_intensity (q : I → ℝ) (a b : I) (u : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ t in (0 : ℝ)..u, w t * intensity g q a b t) =
      (if a = b then ∫ t in (0 : ℝ)..u, w t * vacuum g (Function.update q a t) else 0) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..u, w t * source g (Function.update q a t) j b := by
  have hc (j : I) : Continuous fun t => g.jump a j * (w t * source g (Function.update q a t) j b) :=
    continuous_const.mul (hw.mul ((continuous_source g j b).comp (continuous_section q a)))
  have hv : Continuous fun t => w t * (if a = b then vacuum g (Function.update q a t) else 0) := by
    by_cases h : a = b
    · simp only [h,ite_true]
      exact hw.mul ((continuous_vacuum g).comp (continuous_section q b))
    · simp only [h,ite_false,mul_zero]
      exact continuous_const
  simp only [intensity,mul_add,Finset.mul_sum,mul_left_comm (w _) (g.jump _ _)]
  rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun j _ => hc j).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  by_cases h : a = b <;> simp [h]

theorem source_section {q : I → ℝ} (hq : 0 ≤ q) (a b : I) {u : ℝ} (hu : 0 ≤ u) :
    source g (Function.update q a u) a b =
      ∫ t in (0 : ℝ)..u, intensity g q a b t := by
  rw [source_step g _ (update_nonneg hq a hu)]
  simpa only [Function.update_self,Function.update_idem,one_mul] using
    (integral_intensity g q a b u (continuous_const (y := (1 : ℝ)))).symm

theorem source_intensity {q : I → ℝ} (hq : 0 ≤ q) (a b : I) :
    source g q a b = ∫ t in (0 : ℝ)..q a, intensity g q a b t := by
  simpa only [Function.update_eq_self] using source_section g hq a b (show 0 ≤ q a from hq a)

private theorem primitive_integral {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    (∫ t in (0 : ℝ)..u, ∫ r in (0 : ℝ)..t, f r) =
      ∫ t in (0 : ℝ)..u, (u - t) * f t := by
  have hd (t : ℝ) : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => u - t) (u' := fun _ => (-1 : ℝ)) (v' := f)
    (fun t _ => (hasDerivAt_id' t).const_sub u) (fun t _ => hd t)
    (continuous_const.intervalIntegrable 0 u) (hf.intervalIntegrable 0 u)
  simpa using he.symm

/-- Pairing the first time mark to the active vertex integrates its first
holding interval, including the terminal interval of a zero-step bridge. -/
theorem first_time {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    (if a = x then ∫ t in (0 : ℝ)..q a, source g (Function.update q a t) b x else 0) =
      ∫ t in (0 : ℝ)..q a, (q x - Function.update q a t x) * intensity g q a b t := by
  by_cases h : a = x
  · subst x
    simp only [ite_true,Function.update_self]
    rw [← primitive_integral (continuous_intensity g q a b)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (show 0 ≤ q a from hq a)] at ht
    have he := source_section g hq a b ht.1
    rw [source_eq,response_comm,← source_eq] at he
    exact he
  · simp [h,Function.update_of_ne (Ne.symm h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
