module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Distribution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Mean
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Project the angular label into the open chart interval.
A bounded density costs only its essential bound and leaves the
constant independent of both the test and the starting time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart

open Real Set MeasureTheory Filter
open scoped ENNReal
open Loop
open Loop.Ratio (radius)
open Loop.Probe.Tip.Chart

variable {η : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {p T : ℝ}

private theorem interior_ratio (hz : z ∈ patch) : radius z ∈ Ioo (1:ℝ) 2 := by
  have hu := (Ratio.radius_mem hz).2
  obtain ⟨⟨h₁,h₂⟩,hy,hy'⟩ := hz
  have hx : |π/2-z.1| ≤ 1/50 := abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hs : 999/1000 < sin z.1 := by
    rw [← cos_pi_div_two_sub]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hsq
    linarith only [hsq,one_sub_sq_div_two_le_cos (x := π/2-z.1)]
  let u := π/6-z.2
  have hp : 1/300 < u := by unfold u; linarith only [hy',pi_gt_d2]
  have hp' : u ≤ 1/20 := by unfold u; linarith only [hy,pi_lt_d2]
  have hq : 0 < u := by linarith only [hp]
  have hv : 1/500 < sin u := by
    linarith only [sin_gt_sub_cube hq,hp,pow_le_pow_left₀ hq.le hp' 3]
  have hw : 1/2 ≤ cos (π/6) := by
    have h : π/6 ≤ 1 := by linarith only [pi_lt_d2]
    linarith only [one_sub_sq_div_two_le_cos (x := π/6),
      pow_le_pow_left₀ (by positivity : 0 ≤ π/6) h 2]
  have hm : sin z.2 ≤ 499/1000 := by
    have h := mul_le_mul hw hv.le (by norm_num) (by linarith only [hw])
    rw [show z.2 = π/6-u by unfold u; ring,sin_sub,sin_pi_div_six]
    linarith only [h,cos_le_one u]
  have hd : 0 < sin z.2 := sin_pos_of_pos_of_lt_pi (by linarith only [hy])
    (by linarith only [hy',pi_gt_three])
  refine ⟨?_,hu⟩
  rw [Ratio.radius,lt_sub_iff_add_lt,lt_div_iff₀ hd]
  linarith only [hs,hm]

theorem label (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) :
    ∀ᵐ k ∂(Probe.distribution hw hn).toMeasure, k ∈ Ioo (1:ℝ) 2 :=
  Probe.supported hw hn (fun _ hz => interior_ratio (hs hz)) measurableSet_Ioo

theorem measured (hp : Small p) (j : End) (hT : 0 ≤ T) {ρ : ProbabilityMeasure ℝ}
    (hρ : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1:ℝ) 2)
    (hD : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ → ℝ) (B D s : ℝ),
      Measurable (Function.uncurry f) → (∀ k r, f k r ∈ Icc 0 B) → 0 ≤ D →
      (∀ u > (0:ℝ), (∫ r in Ioo (u*left p j) (u*right p j),
        r * f (ratio p j (r/u)) r) ≤ D) →
      (∫ z, Probe.scale s z ^ 2 * f z.2 (Probe.scale s z) ∂Probe.product ρ T) ≤ C*D := by
  obtain ⟨C,hc,hC⟩ := transport hp j hT
  obtain ⟨L,hl,hL⟩ := hD
  refine ⟨L.toReal*C,by positivity,?_⟩
  intro f B D s hf hb hd hu
  let F (x k : ℝ) := (exp (s+x))^2 * f k (exp (s+x))
  have he : ρ.toMeasure ≤ L • (volume.restrict (Ioc (1:ℝ) 2)) := by
    have hs : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioc (1:ℝ) 2 :=
      hρ.mono fun _ hk => Ioo_subset_Ioc_self hk
    rw [← Measure.restrict_eq_self_of_ae_mem hs, ← Measure.restrict_smul]
    exact Measure.restrict_mono Subset.rfl hL
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (1:ℝ) 2))) := by
    have hm : Measurable (Function.uncurry F) := by
      have h : Measurable (fun z : ℝ × ℝ => exp (s+z.1)) :=
        (measurable_const.add measurable_fst).exp
      exact (h.pow_const 2).mul (hf.comp (measurable_snd.prodMk h))
    rw [Measure.prod_restrict]
    have hfin : (volume.prod volume) (Ioc 0 T ×ˢ Ioc (1:ℝ) 2) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    refine (integrableOn_const (C := exp (s+T)^2 * B) hfin).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    dsimp only [Function.uncurry,F]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hb _ _).1)]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (add_le_add_right hz.1.2 s)) 2) (hb _ _).2 (hb _ _).1 (sq_nonneg _)
  have hi' : Integrable (Function.uncurry F) (Probe.product ρ T) := by
    apply (hi.smul_measure hl).mono_measure
    rw [← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl he
  have hh (x : ℝ) : IntegrableOn (F x) (Ioc (1:ℝ) 2) := by
    have hg : Measurable (fun k => f k (exp (s+x))) :=
      hf.comp (measurable_id.prodMk measurable_const)
    refine Integrable.const_mul (f := fun k => f k (exp (s+x))) ?_ _
    refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono' hg.aestronglyMeasurable ?_
    exact .of_forall fun k => by rw [Real.norm_of_nonneg (hb _ _).1]; exact (hb _ _).2
  change (∫ z, Function.uncurry F z ∂Probe.product ρ T) ≤ _
  rw [Probe.product,integral_prod _ hi',mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC f B D s hf hb hd hu) ENNReal.toReal_nonneg)
  rw [← integral_const_mul]
  refine integral_mono hi'.integral_prod_left (hi.integral_prod_left.const_mul _) ?_
  intro x
  have ht := integral_mono_measure he (show 0 ≤ᵐ[L • volume.restrict (Ioc (1:ℝ) 2)] F x from
    .of_forall fun k => mul_nonneg (sq_nonneg _) (hb _ _).1) ((hh x).smul_measure hl)
  rw [integral_smul_measure,smul_eq_mul] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart
