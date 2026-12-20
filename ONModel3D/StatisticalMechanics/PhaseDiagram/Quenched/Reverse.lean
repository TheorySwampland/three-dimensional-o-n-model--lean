module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Recovery
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Probability.Moments.Variance

/-! Reverse conditional means in continuity/marginal.md, lines 38–42
and continuity/quenched.md, line 33. Project onto the decreasing L²
spaces of exterior readings. The common tail representative identifies
their intersection even though the sigma-algebras are not completed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace
open QuantumFieldTheory.SpinField.Critical.Tail.Joining

private theorem tendsto_projection_of_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : ℕ → Submodule ℝ E)
    [∀ n, (U n).HasOrthogonalProjection] (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (hu : Antitone U) (hv : (⨅ n, U n) = V) (x : E) :
    Tendsto (fun n => (U n).starProjection x) atTop (𝓝 (V.starProjection x)) := by
  let W (n : ℕ) := (U n)ᗮ
  have hm : Monotone W := fun _ _ h => Submodule.orthogonal_le (hu h)
  have he : (⨆ n, W n).topologicalClosure = Vᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
    simp only [W, Submodule.orthogonal_orthogonal, hv]
  have hp : (⨆ n, W n).topologicalClosure.starProjection = Vᗮ.starProjection := by
    congr 1
  have ht := (Submodule.starProjection_tendsto_closure_iSup W hm x).const_sub x
  rw [hp] at ht
  simpa only [W, Submodule.starProjection_orthogonal_val, sub_sub_cancel] using ht

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {β m : ℝ}
  {W : Spin N → ℝ}

private theorem tendsto_projection_outside (μ : ProbabilityMeasure (SpinConfiguration N))
    (f : Lp ℝ 2 μ.toMeasure) :
    Tendsto (fun n => (condExpL2 ℝ ℝ (outside_le N (box n)) f : Lp ℝ 2 μ.toMeasure))
      atTop (𝓝 (condExpL2 ℝ ℝ (exterior_le N) f : Lp ℝ 2 μ.toMeasure)) := by
  let U (n : ℕ) := lpMeas ℝ ℝ (outside N (box n)) 2 μ.toMeasure
  let V := lpMeas ℝ ℝ (exterior N) 2 μ.toMeasure
  have hbox : Monotone box := monotone_nat_of_le_succ Pressure.box_succ
  have hu : Antitone U := by
    intro a b hab g hg
    have hout : outside N (box b) ≤ outside N (box a) :=
      fun _ h => ⟨h.1, fun σ τ he => h.2 σ τ fun x hx => he x (mt (@hbox a b hab x) hx)⟩
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hg).mono hout)
  have hv : (⨅ n, U n) = V := by
    apply le_antisymm
    · intro g hg
      exact mem_lpMeas_iff_aestronglyMeasurable.mpr (exterior_version fun r =>
        mem_lpMeas_iff_aestronglyMeasurable.mp ((iInf_le U r) hg))
    · refine le_iInf fun r g hg => mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
      exact (mem_lpMeas_iff_aestronglyMeasurable.mp hg).mono (exterior_le_outside N (box r))
  have hU (n : ℕ) : (U n).HasOrthogonalProjection := by
    have : Fact (outside N (box n) ≤ (inferInstance : MeasurableSpace (SpinConfiguration N))) :=
      ⟨outside_le _ _⟩
    unfold U
    infer_instance
  have hV : V.HasOrthogonalProjection := by
    have : Fact (exterior N ≤ (inferInstance : MeasurableSpace (SpinConfiguration N))) :=
      ⟨exterior_le _⟩
    unfold V
    infer_instance
  exact tendsto_projection_of_antitone U V hu hv f

theorem tendsto_sq_resample_sub_tail (hg : IsGibbsState β μ) (F : C(SpinConfiguration N, ℝ)) :
    Tendsto (fun n => ∫ σ, (resample β (box n) F σ - P μ F σ) ^ 2 ∂μ.toMeasure)
      atTop (𝓝 0) := by
  have hf : MemLp F 2 μ.toMeasure := F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  let f := hf.toLp F
  let u (n : ℕ) : Lp ℝ 2 μ.toMeasure := condExpL2 ℝ ℝ (outside_le N (box n)) f
  let v : Lp ℝ 2 μ.toMeasure := condExpL2 ℝ ℝ (exterior_le N) f
  have ht : Tendsto u atTop (𝓝 v) := tendsto_projection_outside μ f
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hl
  refine hl.congr fun n => ?_
  have hu : ⇑(u n) =ᵐ[μ.toMeasure] resample β (box n) F :=
    (hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (outside_le N (box n))).trans
      (resample_condExp hg _ F).symm
  have hv : ⇑v =ᵐ[μ.toMeasure] P μ F :=
    hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (exterior_le N)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (u n) v, hu, hv] with σ he he₁ he₂
  simp only [he, Pi.sub_apply, he₁, he₂, Real.inner_apply, sq]

theorem tendsto_conditional_of_tail (hg : IsGibbsState β μ) (hW : Continuous W)
    (hm : P μ ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩ =ᵐ[μ.toMeasure] fun _ => m) :
    Tendsto (fun n => ∫ σ, |conditional β (box n) W σ - m| ∂μ.toMeasure) atTop (𝓝 0) := by
  let F : C(SpinConfiguration N, ℝ) := ⟨fun σ => W (σ 0), hW.comp (continuous_apply 0)⟩
  have hs : Tendsto (fun n => ∫ σ, (conditional β (box n) W σ - m) ^ 2 ∂μ.toMeasure)
      atTop (𝓝 0) := by
    refine (tendsto_sq_resample_sub_tail hg F).congr fun n => integral_congr_ae ?_
    filter_upwards [hm] with σ hσ
    change (conditional β (box n) W σ - P μ F σ) ^ 2 = _
    rw [show P μ F σ = m from hσ]
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ht
  let D := fun σ => |conditional β (box n) W σ - m|
  have hc : Continuous D := ((continuous_conditional β (box n) hW).sub continuous_const).abs
  have hv := variance_nonneg D μ.toMeasure
  rw [variance_eq_sub (hc.memLp_of_hasCompactSupport (.of_compactSpace _))] at hv
  apply Real.le_sqrt_of_sq_le
  simpa only [D, Pi.pow_apply, sq_abs] using sub_nonneg.mp hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
