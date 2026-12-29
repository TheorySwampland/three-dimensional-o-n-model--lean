module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit.Gaussian

/-! Fixed finite white information tables pass to an exhausting
free-volume limit with their labels and precision held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open scoped Topology
open NonGaussian (betaChi)
open PhaseDiagram.XY (aligned)
open Equator.Window.Ramp

theorem uniformLogDensity (X : ℝ) (U J : Finset Site) (D : Finset White.Tag) :
    ∃ K : ℝ, ∀ (μ : Channel.State) (p : White.Sample),
      |Real.log (White.density μ X U J D p)| ≤ K + White.envelope X D p := by
  have hc := (continuous_actual_joint U).log (fun p => (Budget.positive p.1 U p.2).ne')
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K,fun μ p => ?_⟩
  let L := K + White.envelope X D p
  have he (η : Pattern 2 (U \ J)) :
      |Real.log (White.weight μ X U D (White.fill (U \ J) (p,η)))| ≤ L := by
    let w := White.fill (U \ J) (p,η)
    rw [White.weight,Real.log_mul (Budget.positive ..).ne' (Real.exp_ne_zero _),Real.log_exp]
    have hk : |Real.log (Budget.actual μ U w.1)| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact hK (μ,w.1) (Set.mem_univ _)
    exact (abs_add_le _ _).trans (add_le_add hk (White.envelope_bound X D w))
  have hm (η : Pattern 2 (U \ J)) :
      Real.exp (-L) ≤ White.weight μ X U D (White.fill (U \ J) (p,η)) ∧
      White.weight μ X U D (White.fill (U \ J) (p,η)) ≤ Real.exp L := by
    obtain ⟨hl,hr⟩ := abs_le.mp (he η)
    exact ⟨(Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (White.weight_pos ..)),
      (Real.exp_log (White.weight_pos ..)).symm.trans_le (Real.exp_le_exp.mpr hr)⟩
  have hi := White.fiber_integrable μ X U (U \ J) D p
  have hl : Real.exp (-L) ≤ White.density μ X U J D p := by
    simpa only [integral_const,probReal_univ,one_smul,White.density] using
      integral_mono (integrable_const _) hi (fun η => (hm η).1)
  have hr : White.density μ X U J D p ≤ Real.exp L := by
    simpa only [integral_const,probReal_univ,one_smul,White.density] using
      integral_mono hi (integrable_const _) (fun η => (hm η).2)
  exact abs_le.mpr ⟨(Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hl),
    (Real.log_le_log (White.density_pos ..) hr).trans_eq (Real.log_exp _)⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Channel.State} {ν : Channel.State}

theorem tendsto_whiteCharge (hu : Tendsto u l (𝓝 ν)) (X : ℝ) (a : Label) :
    Tendsto (fun i => White.charge (u i) X a) l (𝓝 (White.charge ν X a)) := by
  cases a with
  | inl x => exact tendsto_const_nhds
  | inr j =>
    apply tendsto_whiteIntegral hu X
      (F := fun p => White.entry X j p.2) ((White.continuous_entry X j).comp continuous_snd)
      (fun _ => White.measurable_entry X j) (gaussianEnvelope_integrable X {j})
    intro μ σ z
    rw [Real.norm_eq_abs]
    have h := White.envelope_bound X {j} (White.record X (σ,z))
    rw [sum_singleton] at h
    exact h.trans (envelope_record X {j} (σ,z))

theorem tendsto_whiteEntropy (hu : Tendsto u l (𝓝 ν)) (X : ℝ) (A : Finset Label)
    (U : Finset Site) (hJ : A.toLeft ⊆ U) (hD : ∀ j ∈ A.toRight, j.1 ∈ U)
    (hvol : ∀ᶠ i in l, ResamplesWindow betaChi U (u i))
    (hν : ResamplesWindow betaChi U ν) :
    Tendsto (fun i => White.H (u i) X A) l (𝓝 (White.H ν X A)) := by
  let F (q : Channel.State × White.Sample) :=
    Real.log (White.density q.1 X U A.toLeft A.toRight q.2)
  have hF : Continuous F := (continuous_white_density X U A.toLeft A.toRight).log
    fun q => (White.density_pos q.1 X U A.toLeft A.toRight q.2).ne'
  obtain ⟨K,hK⟩ := uniformLogDensity X U A.toLeft A.toRight
  have hL := tendsto_whiteIntegral hu X hF
    (fun μ => (White.measurable_density μ X U A.toLeft A.toRight).log)
    ((integrable_const K).add (gaussianEnvelope_integrable X A.toRight)) (fun μ σ z => by
      rw [Real.norm_eq_abs]
      exact (hK μ _).trans (add_le_add le_rfl (envelope_record X A.toRight (σ,z))))
  have hs := tendsto_finsetSum A fun a _ => tendsto_whiteCharge hu X a
  have he (μ : Channel.State) (hμ : ResamplesWindow betaChi U μ) :
      (∑ a ∈ A, White.charge μ X a) - (∫ p, F (μ,p) ∂White.law μ X) = White.H μ X A := by
    unfold White.H
    congr 1
    rw [← Shell.labels_eq A,White.cost_eq X hμ hJ hD]
  have h := hs.sub hL
  rw [he ν hν] at h
  exact h.congr' (hvol.mono fun i hi => he (u i) hi)

theorem tendsto_free_whiteEntropy (hν : IsFreeBoundaryState betaChi ν) (X : ℝ) (A : Finset Label) :
    Tendsto (fun Λ : Finset Site => White.H (volumeLaw betaChi Λ 0 aligned) X A)
      atTop (𝓝 (White.H ν X A)) := by
  let U := A.toLeft ∪ A.toRight.image Prod.fst
  exact tendsto_whiteEntropy (free_tendsto hν) X A U subset_union_left
    (fun j hj => mem_union_right _ (mem_image_of_mem _ hj))
    (free_resamples U) (resamplesWindow_of_gibbs (free_isGibbs hν) U)

theorem tendsto_free_cmi (hν : IsFreeBoundaryState betaChi ν) (X : ℝ) (P J Q : Finset Label) :
    Tendsto (fun Λ : Finset Site => cmi (White.H (volumeLaw betaChi Λ 0 aligned) X) P J Q)
      atTop (𝓝 (cmi (White.H ν X) P J Q)) := by
  simpa only [cmi] using
    (((tendsto_free_whiteEntropy hν X (P ∪ J)).add (tendsto_free_whiteEntropy hν X (J ∪ Q))).sub
      (tendsto_free_whiteEntropy hν X J)).sub (tendsto_free_whiteEntropy hν X (P ∪ J ∪ Q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
