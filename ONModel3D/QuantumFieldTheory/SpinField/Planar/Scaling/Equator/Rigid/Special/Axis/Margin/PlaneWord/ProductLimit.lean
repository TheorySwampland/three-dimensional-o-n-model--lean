module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation

/-! A finite product converges in mean when its factors converge in measure and its squares have bounded integrals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Filter MeasureTheory Finset
open scoped Topology BigOperators ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → I → Ω → ℝ} {v : I → Ω → ℝ}

private theorem extract (h : ∀ i, TendstoInMeasure μ (fun n => u n i) atTop (v i))
    (s : Finset I) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ w ∂μ, ∀ i ∈ s,
      Tendsto (fun n => u (b n) i w) atTop (𝓝 (v i w)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,ae_of_all _ fun _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,haa⟩ := ih
    obtain ⟨b,hb,hbb⟩ := ((h i).comp ha.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨a ∘ b,ha.comp hb,?_⟩
    filter_upwards [haa,hbb] with w hw hw' j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hw'
    exact (hw j hj).comp hb.tendsto_atTop

private theorem unifIntegrable_of_square {f : ℕ → Ω → ℝ}
    {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hb : ∀ n, eLpNorm (f n) 2 μ ≤ C) :
    UnifIntegrable f 1 μ := by
  refine unifIntegrable_iff'.mpr fun ε hε => ⟨(ε / C)^2,?_ ,?_⟩
  · exact ENNReal.pow_pos (ENNReal.div_pos hε.ne' hCtop) _
  intro n s hs hδ
  have hq := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s)
    (p := 1) (q := 2) (by norm_num) (hm n).restrict
  rw [Measure.restrict_apply_univ] at hq
  norm_num at hq
  refine hq.trans ((mul_le_mul' ((eLpNorm_restrict_le (f n) 2 μ s).trans (hb n))
    (ENNReal.rpow_le_rpow hδ (by norm_num : 0 ≤ (1/2 : ℝ)))).trans_eq ?_)
  rw [show (1/2:ℝ) = ((↑(2:ℕ):ℝ)⁻¹) by norm_num, ENNReal.pow_rpow_inv_natCast (by decide),
    ENNReal.mul_div_cancel hC₀ hCtop]

variable [Fintype I] [IsFiniteMeasure μ]

/-- Convergence of a finite product in mean from an integrable uniform square bound. -/
theorem integral_product_limit
    (hm : ∀ n i, AEStronglyMeasurable (u n i) μ)
    (h : ∀ i, TendstoInMeasure μ (fun n => u n i) atTop (v i))
    {R : ℝ} (hb : ∀ n, Integrable (fun w => (∏ i, u n i w)^2) μ ∧
      (∫ w, (∏ i, u n i w)^2 ∂μ) ≤ R) :
    Integrable (fun w => ∏ i, v i w) μ ∧
      Tendsto (fun n => ∫ w, ∏ i, u n i w ∂μ) atTop (𝓝 (∫ w, ∏ i, v i w ∂μ)) := by
  let f (n : ℕ) (w : Ω) := ∏ i, u n i w
  let g (w : Ω) := ∏ i, v i w
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    have he : f n = ∏ i, u n i := funext fun w => (Finset.prod_apply w _ _).symm
    rw [he]
    exact Finset.aestronglyMeasurable_prod _ fun i _ => hm n i
  have h₂ (n : ℕ) : MemLp (f n) 2 μ := (memLp_two_iff_integrable_sq (hf n)).mpr (hb n).1
  let C := ENNReal.ofReal (max 1 (R ^ ((2:ℝ)⁻¹)))
  have hC₀ : C ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))).ne'
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB (n : ℕ) : eLpNorm (f n) 2 μ ≤ C := by
    rw [(h₂ n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun w => sq_nonneg (f n w))
      (hb n).2 (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans (le_max_right _ _))
  have hu := unifIntegrable_of_square hC₀ hCtop hf hB
  obtain ⟨b,_,ha⟩ := extract h (univ : Finset I)
  have ha' : ∀ᵐ w ∂μ, Tendsto (fun n => f (b n) w) atTop (𝓝 (g w)) := by
    filter_upwards [ha] with w hw
    exact tendsto_finsetProd _ fun i hi => hw i hi
  have hg₀ := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hf (b n)) ha'
  have hLg : eLpNorm g 2 μ ≤ C := Lp.eLpNorm_le_of_ae_tendsto
    (.of_forall fun n => hB (b n)) (fun n => hf (b n)) hg₀ ha'
  have hg₂ : MemLp g 2 μ := hLg.trans_lt (lt_top_iff_ne_top.mpr hCtop)
  have hg := hg₂.integrable one_le_two
  refine ⟨hg,tendsto_of_subseq_tendsto fun j hj => ?_⟩
  obtain ⟨d,_,hd⟩ := extract (u := fun n => u (j n)) (fun i => (h i).comp hj) (univ : Finset I)
  have hd' : ∀ᵐ w ∂μ, Tendsto (fun n => f (j (d n)) w) atTop (𝓝 (g w)) := by
    filter_upwards [hd] with w hw
    exact tendsto_finsetProd _ fun i hi => hw i hi
  have hl := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => hf (j (d n))) (memLp_one_iff_integrable.mpr hg) (hu.comp (j ∘ d)) hd'
  exact ⟨d,tendsto_integral_of_L1' g (.of_forall fun n => (h₂ (j (d n))).integrable one_le_two) hl⟩

open NonGaussian.Charge.Truncation (clip continuous_clip clip_eq abs_clip_le) in
omit [IsFiniteMeasure μ] in
/-- Symmetric real cutoff of every factor converges to the same joint moment. -/
theorem integral_product_clip (hm : ∀ i, AEStronglyMeasurable (v i) μ)
    (hv : Integrable (fun w => ∏ i, v i w) μ) :
    Tendsto (fun c : ℝ => ∫ w, ∏ i, clip c (v i w) ∂μ)
      atTop (𝓝 (∫ w, ∏ i, v i w ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖∏ i, v i w‖)
    (.of_forall fun c => by
      rw [show (fun w => ∏ i, clip c (v i w)) = ∏ i, (fun w => clip c (v i w)) from
        funext fun w => (Finset.prod_apply w univ (fun i x => clip c (v i x))).symm]
      exact Finset.aestronglyMeasurable_prod _ fun i _ =>
        (continuous_clip c).comp_aestronglyMeasurable (hm i)) ?_ hv.norm ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with c hc
    refine .of_forall fun w => ?_
    simp only [norm_prod,Real.norm_eq_abs]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le hc _
  refine .of_forall fun w => tendsto_finsetProd _ fun i _ => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |v i w|] with c hc
  exact (clip_eq hc).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
