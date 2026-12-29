module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import Mathlib.Tactic.Linarith

/-! Replacing one box by its marginal conditioned on the magnetic
letter leaves the entire other observation available to the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Filter MeasureTheory
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation
  (cell average project measurable_cell cell_nonzero integral_project_swap)

variable {Ω I : Type} {A B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {K F : Ω × Ω → ℝ}

def averageAt (μ : Measure Ω) (u : Ω → I) (F : Ω × Ω → ℝ) (k : I) (y : Ω) : ℝ :=
  if μ.real (cell u k) = 0 then ∫ x, F (x,y) ∂μ else
    (∫ x in cell u k, F (x,y) ∂μ) / μ.real (cell u k)

theorem averageAt_measurable (hA : A ≤ m) (hF : Measurable[A.prod B] F) :
    Measurable[(inferInstance : MeasurableSpace I).prod B]
      (fun p : I × Ω => averageAt (m := m) μ u F p.1 p.2) := by
  have hF' := hF.mono (MeasurableSpace.prod_mono hA le_rfl) le_rfl
  refine measurable_from_prod_countable_right fun k => ?_
  by_cases hk : μ.real (cell u k) = 0
  · simpa only [averageAt,ite_eq_left hk] using
      (@StronglyMeasurable.integral_prod_left' Ω Ω ℝ m B μ _ _ _ F hF'.stronglyMeasurable).measurable
  · simpa only [averageAt,ite_eq_right hk] using
      ((@StronglyMeasurable.integral_prod_left' Ω Ω ℝ m B (μ.restrict (cell u k))
        _ _ _ F hF'.stronglyMeasurable).measurable.div_const (μ.real (cell u k)))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem averageAt_bound (h : ∀ q, |F q| ≤ 1) (k : I) (y : Ω) :
    |averageAt μ u F k y| ≤ 1 := by
  by_cases hk : μ.real (cell u k) = 0
  · rw [averageAt,ite_eq_left hk]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
        (.of_forall fun x => h (x,y))).trans_eq (by simp))
  rw [averageAt,ite_eq_right hk,abs_div,abs_of_nonneg measureReal_nonneg,
    div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hk))]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
      (.of_forall fun x => h (x,y))).trans_eq (by simp))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem averageAt_eq_project (q : Ω × Ω) (h : μ (cell u (u q.1)) ≠ 0) :
    averageAt μ u F (u q.1) q.2 = project μ u F q := by
  have hn : μ.real (cell u (u q.1)) ≠ 0 :=
    (ENNReal.toReal_pos h (measure_ne_top μ _)).ne'
  rw [averageAt,ite_eq_right hn,project,average]

private theorem signed_test (hJ : Joint μ A B K) (hA : A ≤ m) (hB : B ≤ m)
    (hF : Measurable[A.prod B] F) (hb : ∀ q, |F q| ≤ 1) :
    (∫ ω, F (ω,ω) ∂μ) = ∫ q, K q * F q ∂μ.prod μ := by
  have hf := hF.mono (MeasurableSpace.prod_mono hA hB) le_rfl
  let f (q : Ω × Ω) : ℝ := (F q + 1)/2
  have h₁ := hJ.test f ((hF.add_const 1).div_const 2) fun q => by
    have h := abs_le.mp (hb q)
    change 0 ≤ (F q + 1)/2 ∧ (F q + 1)/2 ≤ 1
    constructor <;> linarith
  have hm : (∫ q, K q ∂μ.prod μ) = 1 := by
    simpa using (hJ.test (fun _ => 1) measurable_const (by simp)).symm
  have hd : Integrable (fun ω => F (ω,ω)) μ :=
    integrable_bound (hf.comp (measurable_id.prodMk measurable_id))
      (.of_forall fun ω => hb (ω,ω))
  have hi := hJ.integrable.mul_bdd hf.aestronglyMeasurable
    (.of_forall fun q => (Real.norm_eq_abs _).trans_le (hb q))
  change (∫ ω, (F (ω,ω) + 1)/2 ∂μ) = ∫ q, K q * ((F q + 1)/2) ∂μ.prod μ at h₁
  simp only [← mul_div_assoc,mul_add,mul_one,integral_div] at h₁
  rw [integral_add hd (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul,
    integral_add hi hJ.integrable,hm] at h₁
  linarith only [h₁]

theorem resample (hJ : Joint μ A B K) (hA : A ≤ m) (hB : B ≤ m)
    (hu : Measurable[A] u) (hF : Measurable[A.prod B] F) (hb : ∀ q, |F q| ≤ 1) :
    |(∫ ω, F (ω,ω) ∂μ) - ∫ ω, averageAt μ u F (u ω) ω ∂μ| ≤
      ∫ q, |K q - project μ u K q| ∂μ.prod μ := by
  let G (q : Ω × Ω) := averageAt μ u F (u q.1) q.2
  have hG : Measurable[A.prod B] G :=
    (averageAt_measurable (μ := μ) (u := u) hA hF).comp
      ((hu.comp measurable_fst).prodMk measurable_snd)
  have hf := hF.mono (MeasurableSpace.prod_mono hA hB) le_rfl
  have hh := signed_test hJ hA hB hF hb
  have hg := signed_test hJ hA hB hG (fun q => averageAt_bound hb _ _)
  have he : G =ᵐ[μ.prod μ] project μ u F :=
    (Measure.quasiMeasurePreserving_fst.ae (cell_nonzero μ u)).mono fun q h => averageAt_eq_project q h
  have hfg : (fun q => K q * G q) =ᵐ[μ.prod μ] fun q => K q * project μ u F q :=
    he.mono fun q hq => congrArg (K q * ·) hq
  rw [integral_congr_ae hfg] at hg
  rw [integral_project_swap (hu.mono hA le_rfl) hJ.integrable hf hb] at hg
  rw [hh,show (∫ ω, averageAt μ u F (u ω) ω ∂μ) = _ from hg]
  have hf' := integrable_bound (μ := μ.prod μ) hf (.of_forall hb)
  have hp := Recovery.Block.Variation.integrable_project (hu.mono hA le_rfl) hJ.integrable
  have hb' : ∀ᵐ q ∂μ.prod μ, ‖F q‖ ≤ 1 := .of_forall fun q =>
    (Real.norm_eq_abs _).trans_le (hb q)
  rw [← integral_sub (hJ.integrable.mul_bdd hf'.aestronglyMeasurable hb')
    (hp.mul_bdd hf'.aestronglyMeasurable hb')]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hJ.integrable.sub hp).abs
    (.of_forall fun q => by
      change |K q * F q - project μ u K q * F q| ≤ _
      rw [← sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
