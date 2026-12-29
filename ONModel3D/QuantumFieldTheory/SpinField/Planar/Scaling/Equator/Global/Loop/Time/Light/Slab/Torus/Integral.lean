module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.State
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Weak limits test bounded measurable functions continuous almost surely
under the limiting law. The push-forward argument uses the interiors of
inverse images of open sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory Set StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {ι X : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
  {μ : ProbabilityMeasure X} {μs : ι → ProbabilityMeasure X}

theorem map_of_ae_continuousAt {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hμ : Tendsto μs l (𝓝 μ)) {F : X → Y} (hF : Measurable F)
    (hc : ∀ᵐ x ∂μ.toMeasure, ContinuousAt F x) :
    Tendsto (fun i => (μs i).map F) l (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  simp_rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hF hU.measurableSet]
  let E := F ⁻¹' U
  have hE : μ.toMeasure (interior E) = μ.toMeasure E := by
    apply measure_congr
    filter_upwards [hc] with x hx
    exact ⟨fun he => interior_subset he,fun he => mem_interior_iff_mem_nhds.mpr
      (hx (hU.mem_nhds he))⟩
  rw [← hE]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans
    (liminf_le_liminf (.of_forall fun _ => measure_mono interior_subset))

private theorem real_integral (hμ : Tendsto μs l (𝓝 μ)) {F : X → ℝ} (hF : Measurable F)
    (hc : ∀ᵐ x ∂μ.toMeasure, ContinuousAt F x) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    Tendsto (fun i => ∫ x, F x ∂(μs i).toMeasure) l (𝓝 (∫ x, F x ∂μ.toMeasure)) := by
  let J := Set.Icc (-C) C
  let G : X → J := fun x => ⟨F x,abs_le.mp (hb x)⟩
  have hG : Measurable G := hF.subtype_mk
  have hCG : ∀ᵐ x ∂μ.toMeasure, ContinuousAt G x := hc.mono fun _ hx => tendsto_subtype_rng.mpr hx
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : C(J,ℝ) := ⟨Subtype.val,continuous_subtypeVal⟩
  have ht := (ProbabilityMeasure.continuous_integral_continuousMap g).tendsto (μ.map G)
  have he (γ : ProbabilityMeasure X) : (∫ x, g x ∂(γ.map G).toMeasure) = ∫ x, F x ∂γ.toMeasure :=
    integral_map hG.aemeasurable g.continuous.aestronglyMeasurable
  have ht' := ht.comp (map_of_ae_continuousAt hμ hG hCG)
  rw [he] at ht'
  exact ht'.congr fun i => he (μs i)

theorem integral_of_ae_continuousAt (hμ : Tendsto μs l (𝓝 μ)) {F : X → ℂ} (hF : Measurable F)
    (hc : ∀ᵐ x ∂μ.toMeasure, ContinuousAt F x) {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) :
    Tendsto (fun i => ∫ x, F x ∂(μs i).toMeasure) l (𝓝 (∫ x, F x ∂μ.toMeasure)) := by
  have hr := real_integral hμ (Complex.continuous_re.measurable.comp hF)
    (hc.mono fun _ hx => Complex.continuous_re.continuousAt.comp hx)
    (fun x => (Complex.abs_re_le_norm (F x)).trans (hb x))
  have hi := real_integral hμ (Complex.continuous_im.measurable.comp hF)
    (hc.mono fun _ hx => Complex.continuous_im.continuousAt.comp hx)
    (fun x => (Complex.abs_im_le_norm (F x)).trans (hb x))
  have hint (γ : ProbabilityMeasure X) : Integrable F γ.toMeasure :=
    (MemLp.of_bound (p := 2) hF.aestronglyMeasurable C (.of_forall hb)).integrable one_le_two
  have h := ((Complex.continuous_ofReal.tendsto _).comp hr).add
    (((Complex.continuous_ofReal.tendsto _).comp hi).mul tendsto_const_nhds (b := Complex.I))
  change Tendsto (fun i => (↑(∫ x, (F x).re ∂(μs i).toMeasure) : ℂ) +
      ↑(∫ x, (F x).im ∂(μs i).toMeasure) * Complex.I) l
      (𝓝 ((↑(∫ x, (F x).re ∂μ.toMeasure) : ℂ) + ↑(∫ x, (F x).im ∂μ.toMeasure) * Complex.I)) at h
  have hre (γ : ProbabilityMeasure X) : (∫ x, (F x).re ∂γ.toMeasure) = (∫ x, F x ∂γ.toMeasure).re :=
    Complex.reCLM.integral_comp_comm (hint γ)
  have him (γ : ProbabilityMeasure X) : (∫ x, (F x).im ∂γ.toMeasure) = (∫ x, F x ∂γ.toMeasure).im :=
    Complex.imCLM.integral_comp_comm (hint γ)
  simpa only [hre,him,Complex.re_add_im] using h

theorem integral {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (p : ∀ i, Site →+ G i) (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    {F : SpinConfiguration 2 → ℂ} (hF : Measurable F) (hc : ∀ᵐ x ∂ν.toMeasure, ContinuousAt F x)
    {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) :
    Tendsto (fun i => ∫ σ, F σ ∂(torusState 2 betaChi (p i)).toMeasure) l (𝓝 (∫ σ, F σ ∂ν.toMeasure)) :=
  integral_of_ae_continuousAt (state hν p hp) hF hc hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
