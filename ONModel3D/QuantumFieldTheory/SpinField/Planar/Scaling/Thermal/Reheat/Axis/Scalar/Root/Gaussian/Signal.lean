module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisWick

/-! The free law at each temperature controls signed finite magnetic
signals by its own susceptibility and same-color Wick bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction

variable {s : Finset Site} {w : Site → ℝ}

private theorem variance_nonnegative (d : Length.Band) (s : Finset Site) (w : Site → ℝ) :
    0 ≤ Signal.variance (XY.freeState d) s w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      ((Length.input d).positive.twoPoint_nonneg _)

private theorem variance_card (d : Length.Band) {n : ℕ} {A : ℝ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, y - x ∈ box n) (hA : 0 ≤ A)
    (hw : ∀ x ∈ s, |w x| ≤ A) :
    Signal.variance (XY.freeState d) s w ≤ (s.card : ℝ) * (A^2 * boxSum (XY.freeState d) n) := by
  have hn := (Length.input d).positive.twoPoint_nonneg
  rw [Signal.variance,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  have hr : (∑ y ∈ s, twoPoint (XY.freeState d) (y - x)) ≤ boxSum (XY.freeState d) n :=
    sum_spinTwoPoint_le hn (hs x hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
    ((mul_le_mul (hw x hx) (hw y hy) (abs_nonneg _) hA).trans_eq (sq A).symm) (hn _)

theorem variance_le_of_box (d : Length.Band) {x₀ : Site} {ℓ K : ℝ}
    (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hs : ∀ x ∈ s, x - x₀ ∈ box ⌊ℓ⌋₊)
    (hw : ∀ x ∈ s, |w x| ≤ K *
      (Real.sqrt (ℓ ^ 3 * boxSum (XY.freeState d) (2 * ⌊ℓ⌋₊)))⁻¹) :
    Signal.variance (XY.freeState d) s w ≤ 27 * K^2 := by
  have hp := zero_lt_one.trans_le hℓ
  have hb := (Length.Return.Active.band d).boxSum_pos (2 * ⌊ℓ⌋₊)
  refine (variance_card d (Signal.translated_sub_mem hs) (by positivity) hw).trans
    ((mul_le_mul_of_nonneg_right (Signal.translated_card_le hℓ hs) (by positivity)).trans_eq ?_)
  rw [mul_pow K,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

private theorem even_bound (d : Length.Band) (s : Finset Site) (w : Site → ℝ)
    (i : Fin 2) (m : ℕ) :
    (∫ σ, (Signal.field s w i σ)^(2*m) ∂(XY.freeState d).toMeasure) ≤
      m.factorial * Signal.variance (XY.freeState d) s w ^ m := by
  have h := Length.input d
  have he := (h.positive.power_le_abs i s w (2*m)).trans_eq
    (h.symmetric.swap_integral s _ i 0 (g := fun x => x^(2*m)) (by fun_prop))
  have hw := (Bridge.freeState_opposite (Length.in_band d.property).1.le).wick
    h.symmetric (by decide) s (fun x => |w x|) (fun _ _ => abs_nonneg _) m
  rw [h.symmetric.integral_weightedSpin_sq h.reflected.stationary] at hw
  rw [← Signal.variance_eq_spinForm] at hw
  norm_num at hw
  simp only [Signal.field_eq_weightedSpin]
  exact he.trans (hw.trans (Signal.coefficient_le m (variance_nonnegative d s w)))

theorem controlled_field (d : Length.Band) {B : ℝ} (hB : Signal.variance (XY.freeState d) s w ≤ B)
    (i : Fin 2) :
    Posterior.Controlled (XY.freeState d) (Signal.rate B) (max 2 B) (Signal.field s w i) := by
  have hf := Signal.continuous_field s w i
  have hg : Continuous fun σ => Real.exp (Signal.rate B * (Signal.field s w i σ)^2) :=
    (continuous_const.mul (hf.pow 2)).rexp
  refine ⟨hf.measurable,(hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
    ?_,hg.integrable_of_hasCompactSupport (.of_compactSpace _),?_⟩
  · apply le_trans _ (hB.trans (le_max_right _ _))
    simpa using even_bound d s w i 1
  · exact (Signal.integral_exp_sq_bound hf (variance_nonnegative d s w) hB
      (even_bound d s w i)).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
