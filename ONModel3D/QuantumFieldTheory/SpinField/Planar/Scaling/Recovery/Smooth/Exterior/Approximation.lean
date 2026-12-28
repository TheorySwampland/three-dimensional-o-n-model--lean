module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Countable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Bounded continuous approximants in the original magnetic region

Take a subsequence of approximants on the countable projected
record and clip them to the given bound. Only the initial reading
needs to satisfy its bound almost surely.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical MeasureTheory QFTInfra.Foundation Filter
open scoped Topology BoundedContinuousFunction

variable {U : Set (Point 2)} {X : Field 2 → ℝ} {M : ℝ}

theorem approximate (μ : FieldLaw 2) (hX : Measurable[information U] X)
    (hM : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ M) :
    ∃ A : ℕ → Field 2 →ᵇ ℝ, (∀ n, Measurable[information U] (A n)) ∧
      (∀ n ω, |A n ω| ≤ M) ∧
      ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => A n ω) atTop (𝓝 (X ω)) := by
  obtain ⟨I,hI,g,hg,he⟩ := countable_record hX
  let _ := hI.to_subtype
  let R := I.domRestrict ∘ record U
  let ρ := μ.toMeasure.map R
  have hr : Continuous R := continuous_pi fun i => continuous_eval_const i.val.val
  have hR : Measurable[information U] R :=
    (Set.measurable_restrict I).comp (comap_measurable (record U))
  have hm : Measurable R := hR.mono (information_le U) le_rfl
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : MemLp g 1 ρ := by
    rw [memLp_map_measure_iff hg.aestronglyMeasurable hm.aemeasurable,← he]
    exact MemLp.of_bound (hX.mono (information_le U) le_rfl).aestronglyMeasurable M
      (by simpa only [Real.norm_eq_abs] using hM)
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ ρ ℝ (p := 1) (by norm_num)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd (hi.toLp g))
  choose F hF using hu
  have hf : TendstoInMeasure ρ (fun n => ⇑(F n)) atTop g := by
    refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) hi.coeFn_toLp
    rw [← hF n]
    exact BoundedContinuousFunction.coeFn_toLp _ _ _ _
  obtain ⟨k,_,hk⟩ := hf.exists_seq_tendsto_ae
  let A (n : ℕ) (ω : Field 2) := max (-M) (min (F (k n) (R ω)) M)
  obtain ⟨ω,hω⟩ := hM.exists
  have hp := (abs_nonneg _).trans hω
  have ha (n) : Continuous (A n) :=
    continuous_const.max (((F (k n)).continuous.comp hr).min continuous_const)
  have hb (n ω) : |A n ω| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hp) (min_le_right _ _)⟩
  refine ⟨fun n => BoundedContinuousFunction.ofNormedAddCommGroup (A n) (ha n) M
    (fun ω => (Real.norm_eq_abs _).trans_le (hb n ω)),?_,hb,?_⟩
  · intro n
    exact measurable_const.max (((F (k n)).continuous.measurable.comp hR).min measurable_const)
  filter_upwards [ae_of_ae_map hm.aemeasurable hk,hM] with ω hω hb'
  have hw : Tendsto (fun n => F (k n) (R ω)) atTop (𝓝 (X ω)) := by
    rw [he]
    exact hω
  have ht' := (tendsto_const_nhds (x := -M)).max (hw.min (tendsto_const_nhds (x := M)))
  rw [min_eq_left (abs_le.mp hb').2, max_eq_right (abs_le.mp hb').1] at ht'
  exact ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
