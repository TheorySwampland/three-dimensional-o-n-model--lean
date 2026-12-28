module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Image

/-! # Measurable total variation costs under changes of the private heights

The sensor count and the deleted sensor are fixed here. A uniform
bound of two holds for all the plans, including the enlarged doses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open StatisticalMechanics Chain.Table
open Gap.Report (Test)

theorem variation {U E : Type} [MeasurableSpace U] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {P Q : U × E → Measure ℝ}
    (hP : Measurable P) (hQ : Measurable Q)
    (hp : ∀ p, IsProbabilityMeasure (P p)) (hq : ∀ p, IsProbabilityMeasure (Q p)) :
    Test (fun u => ∫ v, tvDist (P (u,v)) (Q (u,v)) ∂μ) 2 := by
  let κ : Kernel (U × E) ℝ := ⟨P,hP⟩
  let η : Kernel (U × E) ℝ := ⟨Q,hQ⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  have : IsMarkovKernel η := ⟨hq⟩
  have ht := Gap.Report.variation_test κ η
  exact ⟨(ht.1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    fun u => (ht.comp (measurable_prodMk_left (x := u))).mean μ⟩

variable {U I K : Type} [MeasurableSpace U] [Fintype I] [Fintype K]
    {S : U → I × Fin 2 → Observable} {V : U → I → Axis → Fin 2 → Observable}
    {T : U → K × Fin 2 → Observable} {W : U → K → Axis → Fin 2 → Observable}

theorem boundary_test (ν : Grid.Law) (r : ℕ)
    (hS : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × SpinConfiguration 2 => V p.1 i b j p.2)
    (i : I) (b : Axis) :
    Test (fun u => boundaryDistance ν r (S u) (V u) i b) 2 := by
  let Λ := box (r-1)
  let k : Kernel (U × Source I) (SpinConfiguration 2) :=
    (specification 2 betaChi Λ).comap (fun p => p.2.1) measurable_snd.fst
  have hs (c) : Measurable fun p : (U × Source I) × SpinConfiguration 2 => S p.1.1 c p.2 :=
    (hS c).comp (measurable_fst.fst.prodMk measurable_snd)
  have hv (m a j) :
      Measurable fun p : (U × Source I) × SpinConfiguration 2 => V p.1.1 m a j p.2 :=
    (hV m a j).comp (measurable_fst.fst.prodMk measurable_snd)
  refine variation (ν.toMeasure.prod (Grid.noise I))
    (P := fun p => scoreLaw ν (S p.1) (V p.1) i b p.2)
    (Q := fun p => wallLaw Λ (S p.1) (V p.1) i b p.2) ?_ ?_ ?_ ?_
  · have hm := score_measurable (U := U × Source I) (q := Prod.snd)
      (S := fun p => S p.1) (V := fun p => V p.1) (P := fun _ => ν)
      (Kernel.const _ ν.toMeasure) (fun _ => rfl) hs hv i b measurable_snd
    exact hm
  · have hm := score_measurable (U := U × Source I) (q := Prod.snd)
      (S := fun p => S p.1) (V := fun p => V p.1)
      (P := fun p => updateLaw betaChi Λ p.2.1) k (fun _ => rfl) hs hv i b measurable_snd
    exact hm
  · exact fun p => scoreLaw_probability (S := S p.1) (V := V p.1) ν (fun c => (hS c).comp measurable_prodMk_left)
      (fun m a j => (hV m a j).comp measurable_prodMk_left) i b p.2
  · exact fun p => scoreLaw_probability (S := S p.1) (V := V p.1) (updateLaw betaChi Λ p.2.1)
      (fun c => (hS c).comp measurable_prodMk_left)
      (fun m a j => (hV m a j).comp measurable_prodMk_left) i b p.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
