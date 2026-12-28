module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Information
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! The posterior information varies measurably with a base table
of fixed shape, even when the precision varies by arbitrary measurable
rules. A uniform bound depends only on the two auxiliary tables. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Stress.Fixed.Construction.Posterior
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open scoped ENNReal

namespace Channel

variable {I E F G K Ω : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype F] [Fintype G] [Fintype K] [MeasurableSpace Ω]
    (P : Channel I F) (Q : Channel I G)
    (A : Ω → Channel I K) (d : NonGaussian.Bridge.Graph I E) (S : Finset I)

theorem uniform (B : Channel I K) :
    |B.info P Q d S| ≤
      (Fintype.card F * (Fintype.card G * (2 * ((∑ i, |P.amp i|) * (∑ j, |Q.amp j|)))^2)) / 2 := by
  have ht {J : Type} [Fintype J] (Y : Channel I J) (p : Data I K) (j : J) (η) :
      |Y.test S p j η| ≤ ∑ k, |Y.amp k| := by
    rw [test,scalar,input,signal,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (coord_bound ..)).trans
      (Finset.single_le_sum (f := fun k => |Y.amp k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))
  rw [← Real.norm_eq_abs,info]
  refine (norm_integral_le_of_norm_le_const (μ := (B.joint d S).toMeasure)
    (f := fun p => Precision.information (B.family d S p) (P.test S p) (Q.test S p) 1 1)
    (C := (Fintype.card F * (Fintype.card G *
      (2 * ((∑ i, |P.amp i|) * (∑ j, |Q.amp j|)))^2)) / 2)
    (ae_of_all _ fun p => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  have h₁ : ∀ i, Continuous (P.test S p i) := P.scalar_cont S p.1
  have h₂ : ∀ j, Continuous (Q.test S p j) := Q.scalar_cont S p.1
  rw [Real.norm_of_nonneg (Precision.information_nonneg _ h₁ h₂)]
  exact Precision.information_le _ h₁ h₂ fun h _ k _ =>
    Precision.total_bound _ h₁ h₂ (ht P p) (ht Q p) h k

/-- The whole signal may vary measurably with the plan. The
channel shape is fixed, with no continuity assumption in the plan. -/
def Moves (A : Ω → Channel I K) : Prop :=
  Measurable fun p : Ω × (I → Spin 2) => (A p.1).signal p.2

variable (ha : Moves A)

omit [Fintype K] in
private theorem rotated :
    Measurable fun x : (Ω × Data I K) × (I → Spin 2) => splice S x.2 x.1.2.1 :=
  (continuous_splice S).measurable.comp (measurable_snd.prodMk measurable_fst.snd.fst)

include ha in
private theorem moving_input :
    Measurable fun x : (Ω × Data I K) × (I → Spin 2) =>
      (A x.1.1).signal (splice S x.2 x.1.2.1) := by
  unfold Moves at ha
  exact ha.comp (measurable_fst.fst.prodMk (rotated S))

private theorem on_pair {Y : Type} [MeasurableSpace Y] (B : Y → Y → ℝ)
    (hB : Measurable (fun p : Y × Y => B p.1 p.2))
    {f q : Ω → Y} (hf : Measurable f) (hq : Measurable q) :
    Measurable fun z => B (f z) (q z) :=
  hB.comp (hf.prodMk hq)

include ha in
private theorem moving_pdf :
    Measurable fun x : (Ω × Data I K) × (I → Spin 2) =>
      Heat.pdf 1 ((A x.1.1).signal (splice S x.2 x.1.2.1)) x.1.2.2 := by
  have ht : Measurable (fun x : (Ω × Data I K) × (I → Spin 2) => x.1.2.2) :=
    measurable_fst.snd.snd
  exact on_pair (Heat.pdf (ι := K) 1) (Heat.continuous_pdf 1).measurable
    (moving_input A S ha) ht

include ha in
theorem weight_measurable :
    Measurable fun x : (Ω × Data I K) × (I → Spin 2) =>
      ((A x.1.1).tilt d S x.1.2.1 x.1.2.2).weight 1 x.2 := by
  have hw : Measurable fun x : (Ω × Data I K) × (I → Spin 2) =>
      density d 1 (splice S x.2 x.1.2.1) :=
    (density_one d).measurable.comp (rotated S)
  have he : (fun x : (Ω × Data I K) × (I → Spin 2) =>
      ((A x.1.1).tilt d S x.1.2.1 x.1.2.2).weight 1 x.2) =
      (fun x => density d 1 (splice S x.2 x.1.2.1) *
        Heat.pdf 1 ((A x.1.1).signal (splice S x.2 x.1.2.1)) x.1.2.2) :=
    funext fun x => (A x.1.1).weight_one d S x.1.2.1 x.1.2.2 x.2
  rw [he]
  exact hw.mul (moving_pdf A S ha)

include ha in
theorem evidence_measurable :
    Measurable fun p : Ω × Data I K => (A p.1).evidence d S p.2 :=
  ((weight_measurable A d S ha).stronglyMeasurable.integral_prod_right'
    (ν := LeeYang.prior I 2)).measurable

include ha in
theorem prior_measurable :
    Measurable fun p : Ω × Data I K => ((A p.1).family d S p.2).toMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [family,law_kernel,withDensity_apply _ hs]
  have hu := weight_measurable A d S ha
  have hv := (evidence_measurable A d S ha).comp
    (measurable_fst : Measurable (Prod.fst : ((Ω × Data I K) × (I → Spin 2)) → Ω × Data I K))
  exact (hu.div hv).ennreal_ofReal.lintegral_prod_right'

include ha in
theorem amount_measurable :
    Measurable fun p : Ω × Data I K =>
      Precision.information ((A p.1).family d S p.2) (P.test S p.2) (Q.test S p.2) 1 1 := by
  let m := volume.restrict (Set.Ioc (0:ℝ) 1)
  let E' := Ω × Data I K
  let μ := fun p : Ω × Data I K => (A p.1).family d S p.2
  have ht := prior_measurable A d S ha
  have hm : Measurable fun z : (E' × ℝ) × ℝ =>
      Precision.total (μ z.1.1) (P.test S z.1.1.2) (Q.test S z.1.1.2) z.1.2 z.2 :=
    Precision.measurable_total_family (E := (E' × ℝ) × ℝ) (fun z => μ z.1.1)
      (ht.comp measurable_fst.fst)
      (A := fun z => P.test S z.1.1.2) (B := fun z => Q.test S z.1.1.2)
      (fun i => (P.measurable_test S i).comp (measurable_fst.fst.fst.snd.prodMk measurable_snd))
      (fun j => (Q.measurable_test S j).comp (measurable_fst.fst.fst.snd.prodMk measurable_snd))
      (h := fun z => z.1.2) (k := Prod.snd) measurable_fst.snd measurable_snd
  have he (p : Ω × Data I K) :=
    Precision.integral_total (μ p) (A := P.test S p.2) (B := Q.test S p.2)
      (P.scalar_cont S p.2.1) (Q.scalar_cont S p.2.1)
  have hi : Measurable fun p : Ω × Data I K =>
      2 * Precision.information (μ p) (P.test S p.2) (Q.test S p.2) 1 1 := by
    simp_rw [he,intervalIntegral.integral_of_le zero_le_one]
    exact ((hm.stronglyMeasurable.integral_prod_right' (ν := m)).integral_prod_right'
      (ν := m)).measurable
  simpa only [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using hi.div_const 2

include ha in
theorem info_measurable : Measurable fun t => (A t).info P Q d S := by
  simp only [info,integral_joint]
  have hm := (amount_measurable P Q A d S ha).mul (evidence_measurable A d S ha)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := (LeeYang.prior I 2).prod volume)).measurable.div_const _

include ha in
theorem info_integrable (ρ : Measure Ω) [IsFiniteMeasure ρ] :
    Integrable (fun t => (A t).info P Q d S) ρ := by
  exact Integrable.of_bound (info_measurable P Q A d S ha).aestronglyMeasurable _
    (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (uniform P Q d S (A t)))

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
