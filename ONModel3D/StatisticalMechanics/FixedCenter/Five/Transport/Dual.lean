module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Compact
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Cycle
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Potential

/-! Kantorovich potentials on a compact set and for a Lipschitz cost on the entire space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

section Compact

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {K : Set E} {C D : E × E → ℝ} {μ ν : Measure E} {π : Measure (E × E)}

omit [MetricSpace E] [BorelSpace E] in
theorem IsOptimal.congr (hπ : IsOptimal μ ν C π)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) (h : EqOn C D (K ×ˢ K)) :
    IsOptimal μ ν D π := by
  refine ⟨hπ.toIsPlan, fun ρ hρ => ?_⟩
  have e (σ : Measure (E × E)) (hs : IsPlan μ ν σ) :
      (∫ z, C z ∂σ) = ∫ z, D z ∂σ :=
    integral_congr_ae ((hs.ae_prod hμ hν).mono fun _ hz => h hz)
  rw [← e _ hπ.toIsPlan, ← e _ hρ]
  exact hπ.minimal ρ hρ

theorem exists_dual [ProperSpace E] [IsProbabilityMeasure μ]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (hC : ∃ L, LipschitzOnWith L C (K ×ˢ K)) (hπ : IsOptimal μ ν C π) :
    ∃ φ ψ, Dual K C π φ ψ := by
  obtain ⟨L, hL⟩ := hC
  obtain ⟨D, hD, e⟩ := hL.extend_real
  have := hπ.toIsPlan.probability
  have cy := (hπ.congr hμ hν e).cyclic hD.continuous
    (hπ.toIsPlan.integrable hK hμ hν hD.continuous.continuousOn)
  obtain ⟨φ, ψ, h⟩ := exists_dual_of_cyclic ⟨L, hD⟩ cy
  refine ⟨φ, ψ, h.left, h.right, fun x hx y hy => ?_, ?_⟩
  · rw [e (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)]
    exact h.le x (mem_univ _) y (mem_univ _)
  · filter_upwards [h.eq, hπ.toIsPlan.ae_prod hμ hν] with z hz hz'
    exact hz.trans (e hz').symm

omit [BorelSpace E] in
theorem Dual.integral_eq {φ ψ : E → ℝ} (h : Dual K C π φ ψ) (hπ : IsPlan μ ν π)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    (∫ z, C z ∂π) = (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν := by
  rw [integral_congr_ae (show C =ᵐ[π] fun z => φ z.1 + ψ z.2 from h.eq.mono fun _ hz => hz.symm),
    integral_add (hπ.integrable_fst hφ) (hπ.integrable_snd hψ),
    hπ.integral_fst hφ.aestronglyMeasurable, hπ.integral_snd hψ.aestronglyMeasurable]

omit [BorelSpace E] in
theorem Dual.isOptimal {φ ψ : E → ℝ} (h : Dual K C π φ ψ) (hπ : IsPlan μ ν π)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hC : ∀ ρ, IsPlan μ ν ρ → Integrable C ρ) : IsOptimal μ ν C π := by
  refine ⟨hπ, fun ρ hρ => ?_⟩
  rw [h.integral_eq hπ hφ hψ, ← hρ.integral_fst hφ.aestronglyMeasurable,
    ← hρ.integral_snd hψ.aestronglyMeasurable, ← integral_add (hρ.integrable_fst hφ)
    (hρ.integrable_snd hψ)]
  refine integral_mono_ae ((hρ.integrable_fst hφ).add (hρ.integrable_snd hψ)) (hC ρ hρ) ?_
  filter_upwards [hρ.ae_prod hμ hν] with z hz
  exact h.le z.1 hz.1 z.2 hz.2

end Compact

section Global

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} {π : Measure (E × E)} {C : E × E → ℝ}

theorem integrable_lipschitz [IsFiniteMeasure μ] (hμ : Integrable id μ) {f : E → ℝ}
    (hf : ∃ L, LipschitzWith L f) : Integrable f μ := by
  obtain ⟨L, hL⟩ := hf
  refine ((hμ.norm.const_mul (L : ℝ)).add (integrable_const ‖f 0‖)).mono'
    hL.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have e := hL.norm_sub_le x 0
  rw [sub_zero] at e
  exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add_left e _)

theorem IsPlan.integrable_lipschitz [IsProbabilityMeasure μ] [SecondCountableTopology E]
    (hπ : IsPlan μ ν π) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hC : ∃ L, LipschitzWith L C) : Integrable C π := by
  have := hπ.probability
  have hi : Integrable id π := (hπ.integrable_fst hμ).prodMk (hπ.integrable_snd hν)
  exact Transport.integrable_lipschitz hi hC

theorem exists_dual_univ [ProperSpace E] [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hC : ∃ L, LipschitzWith L C) (hπ : IsOptimal μ ν C π) :
    ∃ φ ψ, Dual univ C π φ ψ := by
  have := hπ.toIsPlan.probability
  exact exists_dual_of_cyclic hC (hπ.cyclic hC.choose_spec.continuous
    (hπ.toIsPlan.integrable_lipschitz hμ hν hC))

end Global

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
