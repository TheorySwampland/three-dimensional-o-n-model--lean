module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Real analytic parameter integrals on a common power series ball

Translating a power series by vectors from a smaller ball gives a
single summable majorant. Integration of the translated coefficients
then gives the power series for the parameter integral.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Filter MeasureTheory Metric FormalMultilinearSeries
open scoped Topology NNReal ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem translated_bound (p : FormalMultilinearSeries ℝ E ℝ) {r : ℝ≥0}
    (hr : (r + r : ℝ≥0∞) < p.radius) :
    ∃ B : ℕ → ℝ, Summable (fun n => B n * (r : ℝ)^n) ∧
      ∀ x : E, ‖x‖₊ ≤ r → ∀ n, ‖p.changeOrigin x n‖ ≤ B n := by
  let M (k : ℕ) (s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }) :=
    ‖p (k + s.1)‖₊ * r ^ s.1
  refine ⟨fun n => ↑(∑' s, M n s), ?_, ?_⟩
  · have hs : Summable fun n => (∑' s, M n s) * r ^ n := by
      simpa only [M, ← NNReal.tsum_mul_right] using
        (NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ hr)).2
    simpa only [NNReal.coe_mul, NNReal.coe_pow] using NNReal.summable_coe.mpr hs
  · intro x hx n
    have h₀ : (r : ℝ≥0∞) < p.radius := le_add_self.trans_lt hr
    have h₁ : (‖x‖₊ : ℝ≥0∞) < p.radius := (ENNReal.coe_le_coe.mpr hx).trans_lt h₀
    rw [← coe_nnNorm, NNReal.coe_le_coe]
    refine (p.nnNorm_changeOrigin_le n h₁).trans ?_
    refine (p.changeOriginSeries_summable_aux₂ h₁ n).tsum_le_tsum
      (fun s => ?_) (p.changeOriginSeries_summable_aux₂ h₀ n)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)

variable [MeasurableSpace X] {μ : Measure X} {s : Set X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem analytic_integral_series {r : ℝ≥0} {x : E} {g : E → X → ℝ}
    {P : X → FormalMultilinearSeries ℝ E ℝ} {B : ℕ → ℝ}
    (hr : 0 < r) (hs : MeasurableSet s) (hμ : μ s < ∞)
    (hb : Summable fun n => B n * (r : ℝ)^n)
    (hp : ∀ n, IntegrableOn (fun y => P y n) s μ)
    (hP : ∀ y ∈ s, ∀ n, ‖P y n‖ ≤ B n)
    (hg : ∀ y ∈ s, HasFPowerSeriesOnBall (fun u => g u y) (P y) x r) :
    AnalyticAt ℝ (fun u => ∫ y in s, g u y ∂μ) x := by
  let Q : FormalMultilinearSeries ℝ E ℝ := fun n => ∫ y in s, P y n ∂μ
  refine ⟨Q, r, Q.le_radius_of_summable_norm ?_, by positivity, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hb.mul_right (μ.real s))
    intro n
    rw [mul_right_comm (B n)]
    exact mul_le_mul_of_nonneg_right
      (norm_setIntegral_le_of_norm_le_const hμ (fun y hy => hP y hy n)) (by positivity)
  · intro v hv
    have hv' : ‖v‖ ≤ (r : ℝ) := by
      rw [← coe_nnNorm, NNReal.coe_le_coe]
      simpa [mem_eball, edist_dist] using (show edist v 0 < r from hv).le
    simp only [Q, ContinuousMultilinearMap.integral_apply (hp _)]
    refine hasSum_integral_of_dominated_convergence (fun n _ => B n * (r : ℝ)^n)
      ?_ ?_ (ae_of_all _ fun _ => hb) (integrableOn_const hμ.ne) ?_
    · exact fun n => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
        (fun _ => v)).continuous.comp_aestronglyMeasurable (hp n).1
    · intro n
      filter_upwards [ae_restrict_mem hs] with y hy
      refine ((P y n).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' _)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hP y hy n) (by positivity))
    · filter_upwards [ae_restrict_mem hs] with y hy
      exact (hg y hy).hasSum hv

variable [OpensMeasurableSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ]
    {f : E × X → ℝ} {w : X → ℝ} {x : E} {y : X}

theorem analytic_integral_patch {r : ℝ≥0} {R : ℝ≥0∞}
    {P : FormalMultilinearSeries ℝ (E × X) ℝ}
    (hf : HasFPowerSeriesOnBall f P (x,y) R)
    (hr : 0 < r) (hR : (r + r : ℝ≥0∞) < R)
    (hm : MeasurableSet s) (hs : s ⊆ closedBall y r) (hw : Continuous w) :
    AnalyticAt ℝ (fun z => ∫ a in s, w a * f (z,a) ∂μ) x ∧
    ∀ᶠ z in 𝓝 x, IntegrableOn (fun a => w a * f (z,a)) s μ := by
  have hK := isCompact_closedBall y (r : ℝ)
  have h₀ : (r : ℝ≥0∞) < R := le_add_self.trans_lt hR
  let δ (a : X) := ((0:E), a-y)
  have he (a) (ha : a ∈ closedBall y r) : ‖δ a‖₊ ≤ r := by
    rw [mem_closedBall, dist_eq_norm] at ha
    rw [← NNReal.coe_le_coe]
    simpa [δ, Prod.norm_def] using (show ‖a-y‖ ≤ r from ha)
  have he' (a) (ha : a ∈ closedBall y r) : (‖δ a‖₊ : ℝ≥0∞) < R :=
    (ENNReal.coe_le_coe.mpr (he a ha)).trans_lt h₀
  have hpow (a) (ha : a ∈ closedBall y r) :
      HasFPowerSeriesOnBall f (P.changeOrigin (δ a)) (x,a) r := by
    have h := hf.changeOrigin (he' a ha)
    have hcenter : (x,y) + δ a = (x,a) := by ext <;> simp [δ]
    rw [hcenter] at h
    refine h.mono (by positivity) (lt_tsub_iff_right.mpr ?_).le
    exact (add_le_add le_rfl (ENNReal.coe_le_coe.mpr (he a ha))).trans_lt hR
  constructor
  · obtain ⟨B,hb,hP⟩ := translated_bound P (hR.trans_le hf.r_le)
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
    let q (a : X) := w a • P.changeOrigin (δ a)
    let g (v : E × X) (a : X) := w a * f (v.1,v.2+a)
    have hi : AnalyticAt ℝ (fun v => ∫ a in s, g v a ∂μ) (x,0) := by
      apply analytic_integral_series (P := q) (B := fun n => C * B n) hr hm
      · exact (measure_mono hs).trans_lt hK.measure_lt_top
      · simpa only [mul_assoc] using hb.mul_left C
      · intro n
        apply IntegrableOn.mono_set _ hs
        apply ContinuousOn.integrableOn_compact hK
        refine hw.continuousOn.smul ?_
        intro a ha
        have ha' : δ a ∈ eball 0 P.radius := by
          simpa only [mem_eball, edist_zero_right, eNorm_eq_nnNorm] using (he' a ha).trans_le hf.r_le
        exact ((P.hasFPowerSeriesOnBall_changeOrigin n (hf.r_pos.trans_le hf.r_le)).analyticAt_of_mem
          ha').continuousAt.comp (f := δ) (by unfold δ; fun_prop) |>.continuousWithinAt
      · intro a ha n
        change ‖w a • P.changeOrigin (δ a) n‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul (hC a (hs ha)) (hP _ (he _ (hs ha)) n)
          (norm_nonneg _) ((norm_nonneg _).trans (hC a (hs ha)))
      · intro a ha
        have h := (hpow a (hs ha)).const_smul (c := w a)
        refine ⟨h.r_le,h.r_pos,fun {v} hv => ?_⟩
        have ee : (x,a) + v = (x + v.1,v.2 + a) := Prod.ext rfl (add_comm a _)
        simpa only [g, q, Pi.smul_apply, smul_eq_mul, Prod.fst_add,Prod.snd_add,
          zero_add,ee] using h.hasSum hv
    have heu : AnalyticAt ℝ (fun z : E => (z,(0:X))) x :=
      analyticAt_id.prod analyticAt_const
    simpa only [g, zero_add, Function.comp_def] using hi.comp (f := fun z : E => (z,(0:X))) heu
  · filter_upwards [ball_mem_nhds x (show (0:ℝ)<r by exact hr)] with z hz
    apply IntegrableOn.mono_set _ hs
    apply ContinuousOn.integrableOn_compact hK
    refine hw.continuousOn.mul ?_
    intro a ha
    have hm : (z,a) ∈ eball (x,a) r := by
      simpa [mem_eball, edist_dist, Prod.dist_eq, mem_ball] using hz
    exact ((hpow a ha).analyticAt_of_mem hm).continuousAt.comp
      (f := fun b => (z,b)) (by fun_prop) |>.continuousWithinAt

/-- Compactly integrating a jointly real analytic kernel against a
continuous weight preserves analyticity in the external parameters. -/
theorem analytic_integral_compact {K : Set X} (hK : IsCompact K)
    (hf : ∀ y ∈ K, AnalyticAt ℝ f (x,y)) (hw : Continuous w) :
    AnalyticAt ℝ (fun z => ∫ a in K, w a * f (z,a) ∂μ) x := by
  let P (s : Set X) := ∃ A : Set X, s ⊆ A ∧ MeasurableSet A ∧
    ∀ t ⊆ A, MeasurableSet t →
      AnalyticAt ℝ (fun z => ∫ a in t, w a * f (z,a) ∂μ) x ∧
      ∀ᶠ z in 𝓝 x, IntegrableOn (fun a => w a * f (z,a)) t μ
  suffices P K by
    obtain ⟨_,h,_,hp⟩ := this
    exact (hp K h hK.measurableSet).1
  apply hK.induction_on (p := P)
  · refine ⟨∅, Set.Subset.rfl, MeasurableSet.empty, ?_⟩
    intro t ht _
    rw [Set.eq_empty_of_subset_empty ht]
    simp only [setIntegral_empty, integrableOn_empty, eventually_true, and_true]
    exact analyticAt_const
  · rintro _ _ hst ⟨A,ht,hA,h⟩
    exact ⟨A,hst.trans ht,hA,h⟩
  · rintro _ _ ⟨A,ha,hA,he⟩ ⟨B,hb,hB,hf'⟩
    refine ⟨A ∪ B, Set.union_subset_union ha hb, hA.union hB,?_⟩
    intro t ht hm
    have h₁ := he (t ∩ A) Set.inter_subset_right (hm.inter hA)
    have h₂ := hf' (t \ A) (fun _ h => (ht h.1).resolve_left h.2) (hm.diff hA)
    rw [← Set.inter_union_sdiff t A]
    constructor
    · apply (h₁.1.add h₂.1).congr
      filter_upwards [h₁.2,h₂.2] with z hz hz'
      exact (setIntegral_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right)
        (hm.diff hA) hz hz').symm
    · filter_upwards [h₁.2,h₂.2] with _ hz hz' using hz.union hz'
  · intro y hy
    obtain ⟨Q,R,hQ⟩ := hf y hy
    obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hQ.r_pos
    have hs₀ : 0 < s := ENNReal.coe_pos.mp hs
    let r := s / 2
    have hr : 0 < r := by unfold r; positivity
    have hR : (r + r : ℝ≥0∞) < R := by
      rw [← ENNReal.coe_add, show r+r=s from add_halves s]
      exact hs'
    refine ⟨closedBall y r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _
      (show (0:ℝ) < r from hr)), _, Set.Subset.rfl, measurableSet_closedBall, ?_⟩
    intro t ht hm
    exact analytic_integral_patch hQ hr hR hm ht hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
