module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Boost

/-! Differentiate a compact test along a one-coordinate path. A common finite set suffices on the part of the path meeting the test support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}

variable {g : Plane → ℝ}

def partialAt (i : Fin 2) (g : Plane → ℝ) (y : Plane) := fderiv ℝ g y (basis i)

theorem partial_cont (i : Fin 2) (hg : ContDiff ℝ 1 g) : Continuous (partialAt i g) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem partial_support (i : Fin 2) (g : Plane → ℝ) :
    Function.support (partialAt i g) ⊆ tsupport g := by
  intro x hx
  apply tsupport_fderiv_subset (𝕜 := ℝ) (f := g)
  apply subset_tsupport
  exact fun he => hx (by rw [partialAt,he]; rfl)

theorem test_radius (hc : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ tsupport g, ‖y‖ ≤ R := by
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨max 1 R,by positivity,fun y hy => (hR y hy).trans (le_max_right ..)⟩

theorem path_deriv {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {μ : Measure T} (i : Fin 2) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (p : ℝ → T → Plane) (u : ℝ → T → ℝ) (hp : ∀ s, Continuous (p s)) (hu : Continuous (u t))
    (hd : ∀ s q, HasDerivAt (fun r => p r q) (u s q • basis i) s)
    {U : Set ℝ} (ho : U ∈ 𝓝 t) {S : Set T} (hs : MeasurableSet S) (hf : μ S < ∞)
    {C : ℝ} (hc' : 0 ≤ C)
    (hb : ∀ᵐ q ∂μ, ∀ s ∈ U, p s q ∈ tsupport g → q ∈ S ∧ |u s q| ≤ C) :
    HasDerivAt (fun r => ∫ q, g (p r q) ∂μ)
      (∫ q, u t q * partialAt i g (p t q) ∂μ) t := by
  obtain ⟨B,hB⟩ := hc.isCompact.exists_bound_of_continuousOn (partial_cont i hg).continuousOn
  have hi : Integrable (fun q => g (p t q)) μ := by
    obtain ⟨A,hA⟩ := hc.isCompact.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ((integrableOn_const (C := |A|) hf.ne).integrable_indicator hs).mono'
      (hg.continuous.comp (hp t)).aestronglyMeasurable ?_
    filter_upwards [hb] with q hq
    by_cases he : g (p t q) = 0
    · rw [he,norm_zero]; exact indicator_nonneg (fun _ _ => abs_nonneg _) _
    have ht := subset_tsupport g (show p t q ∈ Function.support g from he)
    rw [indicator_of_mem (hq t (mem_of_mem_nhds ho) ht).1]
    exact (hA _ ht).trans (le_abs_self _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun r q => g (p r q)) (F' := fun r q => u r q * partialAt i g (p r q))
    (bound := S.indicator (fun _ => C*|B|)) ho
    (.of_forall fun r => (hg.continuous.comp (hp r)).aestronglyMeasurable) hi
    (hu.mul ((partial_cont i hg).comp (hp t))).aestronglyMeasurable ?_
    ((integrableOn_const hf.ne).integrable_indicator hs) ?_).2
  · filter_upwards [hb] with q hq
    intro s hs'
    by_cases he : partialAt i g (p s q) = 0
    · rw [he,mul_zero,norm_zero]; exact indicator_nonneg (fun _ _ => mul_nonneg hc' (abs_nonneg _)) _
    have ht := partial_support i g (show p s q ∈ Function.support _ from he)
    obtain ⟨ha,hu'⟩ := hq s hs' ht
    rw [indicator_of_mem ha,norm_mul,Real.norm_eq_abs (u s q)]
    exact mul_le_mul hu' ((hB _ ht).trans (le_abs_self _)) (norm_nonneg _) hc'
  · refine .of_forall fun q r _ => ?_
    have he := ((hg.differentiable one_ne_zero) (p r q)).hasFDerivAt.comp_hasDerivAt r (hd r q)
    rw [map_smul,smul_eq_mul] at he
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
