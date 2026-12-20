module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Conditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pure
import Mathlib.Probability.Moments.Variance

/-! The pure-state conditional limit in continuity/quenched.md, lines 23–33.
The conditional reading is an exterior cylinder. Its variance is the
covariance with the original reading, which vanishes by purity. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {N : ℕ+} {β b B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : Spin N → ℝ}

theorem tendsto_sq_conditional_sub (hp : IsPureGibbsState β ν) (hW : Continuous W) :
    Tendsto (fun r : ℕ => ∫ σ, (conditional β (box r) W σ -
      (∫ τ, W (τ 0) ∂ν.toMeasure))^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  obtain ⟨μ,hμ,he⟩ := hp.1
  have hg : IsGibbsState β ν := (ProbabilityMeasure.toMeasure_injective he) ▸ hμ
  let j : ↥({0} : Finset Site) := ⟨0,Finset.mem_singleton_self _⟩
  let F : C(Pattern N {0},ℝ) := ⟨fun η => W (η j), hW.comp (continuous_apply j)⟩
  let A := fun r => neighborhood (box r) \ box r
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let G (r : ℕ) : C(Pattern N (A r),ℝ) :=
    ⟨fun η => conditional β (box r) W (fillRegion (A r) τ η),
      (continuous_conditional β (box r) hW).comp (continuous_fill _ _)⟩
  have hG (r : ℕ) (σ : SpinConfiguration N) :
      observe (G r) σ = conditional β (box r) W σ := by
    change conditional β (box r) W (fillRegion (A r) τ (fun i => σ i.val)) = _
    apply dependsOn_conditional β (by simp [box, Fintype.mem_piFinset]) W
    intro x hx
    rw [fillRegion, dite_eq_left (show x ∈ A r from hx)]
  have hA (Λ : Finset Site) : ∀ᶠ r in atTop, Disjoint (A r) Λ := by
    filter_upwards [eventually_subset_box Λ] with r hr
    exact Finset.disjoint_left.mpr fun _ ha hl => (Finset.mem_sdiff.mp ha).2 (hr hl)
  let w : C(Spin N,ℝ) := ⟨W,hW⟩
  have hb (r) : ‖observe (G r)‖ ≤ ‖w‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro σ
    rw [hG, Real.norm_eq_abs, abs_le]
    exact conditional_mem β (box r) hW
      (fun x => abs_le.mp ((Real.norm_eq_abs (W x)) ▸ w.norm_coe_le_norm x)) σ
  refine (tendsto_exterior_covariance hp hg (observe F) G hA _ (norm_nonneg w) hb).congr
    (fun r => ?_)
  have hd : Disjoint (A r) (box r) :=
    Finset.disjoint_left.mpr fun _ ha => (Finset.mem_sdiff.mp ha).2
  have hm : (∫ τ, W (τ 0) ∂ν.toMeasure) = ∫ σ, conditional β (box r) W σ ∂ν.toMeasure :=
    (isGibbsState_iff β ν).mp hg (box r) {0} F
  obtain ⟨P,hP⟩ := exists_product_observe F (G r)
  have hsq := (isGibbsState_iff β ν).mp hg (box r) _ P
  rw [hP] at hsq
  simp only [resample_mul_exterior β _ _ hd, hG] at hsq
  have hL : MemLp (conditional β (box r) W) 2 ν.toMeasure :=
    (continuous_conditional β (box r) hW).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [hm, ← variance_eq_integral hL.aemeasurable, variance_eq_sub hL]
  unfold readings
  rw [hsq]
  simp only [hG, Pi.pow_apply, sq]
  change _ - (∫ τ, W (τ 0) ∂ν.toMeasure) * _ = _
  rw [hm]
  rfl

theorem tendsto_abs_conditional_sub (hp : IsPureGibbsState β ν) (hW : Continuous W) :
    Tendsto (fun r : ℕ => ∫ σ, |conditional β (box r) W σ -
      (∫ τ, W (τ 0) ∂ν.toMeasure)| ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := (tendsto_sq_conditional_sub hp hW).sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun r => ?_) ht
  let m := ∫ τ, W (τ 0) ∂ν.toMeasure
  let D := fun σ => |conditional β (box r) W σ - m|
  have hD : Continuous D := ((continuous_conditional β (box r) hW).sub continuous_const).abs
  have hv := variance_nonneg D ν.toMeasure
  rw [variance_eq_sub (hD.memLp_of_hasCompactSupport (.of_compactSpace _))] at hv
  apply Real.le_sqrt_of_sq_le
  simpa only [D, m, Pi.pow_apply, sq_abs] using sub_nonneg.mp hv

theorem tendsto_log_conditional (hp : IsPureGibbsState β ν) (hW : Continuous W)
    (hb : 0 < b) (hWB : ∀ v, W v ∈ Set.Icc b B) :
    Tendsto (fun r : ℕ => ∫ σ, Real.log (conditional β (box r) W σ) ∂ν.toMeasure)
      atTop (𝓝 (Real.log (∫ τ, W (τ 0) ∂ν.toMeasure))) := by
  let m := ∫ τ, W (τ 0) ∂ν.toMeasure
  have hm : b ≤ m := by
    have hi : Integrable (fun τ => W (τ 0)) ν.toMeasure :=
      (hW.comp (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const b) hi (fun τ => (hWB (τ 0)).1)
  have ht := (tendsto_abs_conditional_sub hp hW).div_const b
  rw [zero_div] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) ht
  let D := conditional β (box r) W
  have hD : Continuous D := continuous_conditional β (box r) hW
  have hd (σ) : b ≤ D σ := (conditional_mem β (box r) hW hWB σ).1
  have hl := hD.log fun σ => (hb.trans_le (hd σ)).ne'
  have he : (∫ σ, Real.log (D σ) ∂ν.toMeasure) - Real.log m =
      ∫ σ, Real.log (D σ) - Real.log m ∂ν.toMeasure := by
    rw [integral_sub (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  change ‖(∫ σ, Real.log (D σ) ∂ν.toMeasure) - Real.log m‖ ≤
    (∫ σ, |D σ - m| ∂ν.toMeasure) / b
  rw [he, ← integral_div]
  refine norm_integral_le_of_norm_le
    (((hD.sub continuous_const).abs.div_const b).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_sub_log_le hb (hd σ) hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
