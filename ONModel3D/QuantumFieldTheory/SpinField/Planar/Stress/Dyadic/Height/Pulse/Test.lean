module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Report

/-! # Local posterior variation under a public family of signals

The prior conditioned on the pinned blocks and the prior conditioned
on the exterior use the same observations. Their true central spin
laws remain measurable as all report heights vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {S : Ω → I × Fin 2 → Observable} (c : Site) (L : ℕ) (v : Site) (J : Finset Site)

omit [Fintype I] in
theorem slice_signal (hS : ∀ u, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 u p.2)
    (x : Ω) (u : I × Fin 2) : Measurable (S x u) :=
  (hS u).comp measurable_prodMk_left

private theorem measure_family
    (hS : ∀ u, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 u p.2)
    (κ : Kernel (Source I) (SpinConfiguration 2)) [IsMarkovKernel κ]
    {P : Source I → Grid.Law} (hκ : ∀ p, κ p = (P p).toMeasure) :
    Measurable fun p : Ω × Source I =>
      image (P p.2) (S p.1) (output (S p.1) p.2) (read (tile c L v)) := by
  have hy : Measurable fun p : Ω × Source I => output (S p.1) p.2 :=
    Measurable.of_eval fun i => ((hS i).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((measurable_pi_apply i).comp measurable_snd.snd)
  exact Height.Distance.image_measurable (S := fun p => S p.1)
    (P := fun p : Ω × Source I => P p.2) (κ.comap Prod.snd measurable_snd)
    (fun p => hκ p.2)
    (fun i => (hS i).comp (measurable_fst.fst.prodMk measurable_snd)) hy
    (F := fun _ => read (tile c L v)) ((continuous_read _).measurable.comp measurable_snd)

theorem meanGap_test (hS : ∀ u, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 u p.2) :
    Test (fun x => meanGap c L (S x) (slice_signal hS x) v J) 2 := by
  let U := ball c L v 3 \ region c L J
  let Y := Pattern 2 (tile c L v)
  let K (p : Ω × Source I) := ringLaw c L (S p.1) (slice_signal hS p.1) v J p.2
  let H (p : Ω × Source I) := freeLaw c L (S p.1) (slice_signal hS p.1) v J p.2
  have hk : Measurable K := measure_family c L v hS
    (P := fun p => updateLaw betaChi U p.1)
    ((specification 2 betaChi U).comap Prod.fst measurable_fst) (fun _ => rfl)
  have hh : Measurable H := measure_family c L v hS
    (P := fun p => referencePrior c L v J p.1)
    ((baseline c L v J).comap (fun p => read (region c L J) p.1)
      ((continuous_read _).measurable.comp measurable_fst)) (fun _ => rfl)
  let κ : Kernel (Ω × Source I) Y := ⟨K,hk⟩
  let η : Kernel (Ω × Source I) Y := ⟨H,hh⟩
  have : IsMarkovKernel κ := ⟨fun p =>
    image_probability (updateLaw betaChi U p.2.1) (slice_signal hS p.1)
      (output (S p.1) p.2) (continuous_read _).measurable⟩
  have : IsMarkovKernel η := ⟨fun p =>
    image_probability (referencePrior c L v J p.2.1) (slice_signal hS p.1)
      (output (S p.1) p.2) (continuous_read _).measurable⟩
  have ht := Gap.Report.variation_test κ η
  let μ := dataLaw c L v I
  have : SFinite μ := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  exact ⟨(ht.1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    fun x => (ht.comp (measurable_prodMk_left (x := x))).mean μ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
