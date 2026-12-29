module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole.Pull

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The entire upper table is read in the same conditional law.
Two finite Jensen inequalities retain its original Lᵖ norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Hole

open Critical Reference MeasureTheory Meet.Reading Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

private theorem finite_jensen {I : Type*} [Fintype I] (w f : I → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ‖∑ i, f i*w i‖ ^ p ≤ ∑ i, w i*‖f i‖^p := by
  have h : ‖∑ i, f i*w i‖ ≤ ∑ i, w i*‖f i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    exact sum_congr rfl fun i _ => by rw [norm_mul,Real.norm_of_nonneg (hw i),mul_comm]
  refine (Real.rpow_le_rpow (norm_nonneg _) h (zero_le_one.trans hp)).trans ?_
  have hf := (convexOn_rpow hp).map_centerMass_le (p := fun i => ‖f i‖)
    (w := w) (t := univ) (fun i _ => hw i) (by rw [ht]; exact zero_lt_one)
    (fun i _ => norm_nonneg (f i))
  simpa only [centerMass,Function.comp_apply,smul_eq_mul,ht,inv_one,one_mul] using hf

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {Q : FieldLaw 2} {W : Reader A} {r : ℕ}
    (J : Channel (width r) A) {T : Finset Site} (g : (↥T → A) → ℝ)

private theorem table_integral (p : ℝ) :
    (∫ σ, ‖(Hilbert.tests q).expand T g σ‖^p ∂q.toMeasure) =
      ∑ x, entries q T x * ‖g x‖^p := by
  let F := fun x => ‖g x‖^p
  have hs := T.measurable_restrict (X := fun _ : Site => A)
  have hfin : Measurable F := measurable_of_finite _
  rw [integral_congr_ae (show (fun σ => ‖(Hilbert.tests q).expand T g σ‖^p) =ᵐ[q.toMeasure]
    F ∘ T.restrict from (Meet.Terminal.evaluate_word q T g).fun_comp (fun x => ‖x‖^p))]
  simp only [Function.comp_apply]
  rw [← integral_map hs.aemeasurable hfin.aestronglyMeasurable,integral_fintype Integrable.of_finite]
  apply sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hs (measurableSet_singleton _)]
  rfl

theorem pull_lpNorm (hdraw : W.sensor.draw Q = q) (hj : J.push q = q)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Low.value W (J.support T) (pull J g)) p Q.toMeasure ≤
      lpNorm ((Hilbert.tests q).expand T g) p q.toMeasure := by
  let S := J.support T
  let F := pull J g
  let Z := Low.value W S F
  let s := p.toReal
  have hp' : 1 ≤ s := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ht hp
  have hm : Measurable Z := measurable_sum _ fun x _ =>
    measurable_const.mul (Image.weight_measurable W S x)
  have hint (x : ↥S → A) : Integrable (fun ω => probability W S x ω * ‖F x‖^s) Q.toMeasure :=
    Image.weighted_integrable (Image.weight_measurable W S x) (Image.weight_bounds W S x)
      (integrable_const _)
  have hI : (∫ ω, ‖Z ω‖^s ∂Q.toMeasure) ≤
      ∑ x, entries q S x * ‖F x‖^s := by
    calc
      _ ≤ ∫ ω, ∑ x, probability W S x ω * ‖F x‖^s ∂Q.toMeasure := by
        refine integral_mono_of_nonneg (.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _)
          (integrable_finsetSum _ fun x _ => hint x) (.of_forall fun ω => ?_)
        exact finite_jensen (fun x => probability W S x ω) F hp'
          (fun x => (Image.weight_bounds W S x ω).1) (Image.weight_total W S ω)
      _ = _ := by
        rw [integral_finsetSum _ (fun x _ => hint x)]
        refine sum_congr rfl fun x _ => ?_
        rw [integral_mul_const,← hdraw,Sensor.draw_entries]
        rfl
  have hJ : (∑ x, entries q S x * ‖F x‖^s) ≤ ∑ y, entries q T y * ‖g y‖^s := by
    calc
      _ ≤ ∑ x, entries q S x * (∑ y, (J.block T x).mass y * ‖g y‖^s) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have h := finite_jensen (J.block T x).mass g hp'
          (fun y => (UniqueCFT.Report.Law.positive _ y).le) (UniqueCFT.Report.Law.total _)
        simpa only [F,pull,UniqueCFT.Report.Law.mean,mul_comm (g _) _] using h
      _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        simp_rw [← mul_assoc]
        rw [← sum_mul,← J.update,hj]
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  change lpNorm Z p Q.toMeasure ≤ _
  rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ ht hm.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp₀ ht (Lp.memLp _).aestronglyMeasurable,
    table_integral (q := q) g]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (hI.trans hJ) (inv_nonneg.mpr (zero_le_one.trans hp'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Hole
end
