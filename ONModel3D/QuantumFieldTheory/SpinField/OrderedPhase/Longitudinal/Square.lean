module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Linear

/-! The square of a box average is a finite sum of translated
two-site products. Its centered square only reads sites in the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory
open StatisticalMechanics (shift continuous_shift)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsFiniteMeasure μ]
  {U V : SpinConfiguration N → ℝ}

theorem zeroCross_windowMean_sq (hr : IsReflectionPositiveState μ) (hU : Continuous U)
    (hV : MemLp V 2 μ) (hz : ∀ u v : Site, ZeroCross μ ((U ∘ shift u) * (U ∘ shift v)) V)
    (b : ℕ) : ZeroCross μ ((((box b).card : ℝ)⁻¹ • windowSum b U)^2) V := by
  let F (p : Site × Site) := (U ∘ shift p.1) * (U ∘ shift p.2)
  have hi (p : Site × Site) : MemLp (F p) 2 μ :=
    ((hU.comp (continuous_shift p.1)).mul (hU.comp (continuous_shift p.2))).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := ZeroCross.sum hr (box b ×ˢ box b) F (fun p _ => hi p) hV (fun p _ => hz p.1 p.2)
  rw [Finset.sum_product] at h
  rw [smul_pow,sq (windowSum b U),windowSum,Finset.sum_mul_sum]
  exact h.smul _

theorem continuous_windowSum (hU : Continuous U) (b : ℕ) : Continuous (windowSum b U) :=
  (continuous_finsetSum (box b) (fun x _ => hU.comp (continuous_shift x))).congr
    fun σ => (windowSum_apply b U σ).symm

theorem isLocalL2_windowMean_sub_sq (hU : Continuous U)
    (hl : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) U) (b : ℕ) (m : ℝ) :
    IsLocalL2 μ (Metric.closedBall 0 b)
      (fun σ => ((((box b).card : ℝ)⁻¹ • windowSum b U) σ - m)^2) := by
  have hc : Continuous (fun σ => ((((box b).card : ℝ)⁻¹ • windowSum b U) σ - m)^2) :=
    (((continuous_windowSum hU b).const_smul _).sub continuous_const).pow 2
  refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),?_⟩
  intro σ τ h
  have he : windowSum b U σ = windowSum b U τ := by
    rw [windowSum_apply,windowSum_apply]
    refine Finset.sum_congr rfl fun x hx => hl.dependsOn ?_
    intro z hz
    have hz' : z = 0 := by simpa using hz
    rw [shift,shift,hz',add_zero]
    exact h x (mem_closedBall_zero_iff.mpr (Critical.mem_box_norm.mp hx))
  simp only [Pi.smul_apply,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
