module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Release

/-! Posterior mixtures of two independent noisy tables bound residual conditional information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Posterior.Precision

section
variable {Z A B : Type} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace Z] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty Z] [Nonempty A] [Nonempty B]

theorem slice_le (ρ : Measure Z) [IsFiniteMeasure ρ]
    (d : Kernel Z (A × B)) (a : Kernel Z A) (b : Kernel Z B)
    [IsMarkovKernel d] [IsMarkovKernel a] [IsMarkovKernel b] :
    excess ((ρ ⊗ₘ d).map MeasurableEquiv.prodAssoc.symm) measurable_fst ≤
      ∫⁻ z, klDiv (d z) ((a z).prod (b z)) ∂ρ := by
  have he := klDiv_map_le (ρ ⊗ₘ d) (ρ ⊗ₘ (a ×ₖ b))
    (show Measurable (MeasurableEquiv.prodAssoc.symm : Z × A × B → (Z × A) × B)
      from MeasurableEquiv.measurable _)
  rw [kl_integral] at he
  simp only [Kernel.prod_apply] at he
  rw [← product_kernel, Measure.compProd_assoc] at he
  exact (excess_min _ measurable_fst b).trans ((marginal_le _ _ _).trans he)

end

section
variable {E Ω K Y : Type} [MeasurableSpace E] [MeasurableSpace Ω] [Fintype K]
    [MeasurableSpace Y]

def generated (κ : Kernel E Ω) (F : Precision.Sample Ω K → Y) (_hf : Measurable F) :
    Kernel E Y := (κ ×ₖ Kernel.const E (Heat.noise K)).map F

instance generated_markov (κ : Kernel E Ω) [IsMarkovKernel κ]
    (F : Precision.Sample Ω K → Y) (hf : Measurable F) :
    IsMarkovKernel (generated κ F hf) :=
  Kernel.IsMarkovKernel.map _ hf

theorem generated_apply (κ : Kernel E Ω) [IsMarkovKernel κ]
    (F : Precision.Sample Ω K → Y) (hf : Measurable F) (e : E) :
    generated κ F hf e = ((κ e).prod (Heat.noise K)).map F := by
  rw [generated, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.const_apply]

theorem generated_joint {W : Type} [MeasurableSpace W] (m : Measure W) [IsFiniteMeasure m]
    (ρ : Measure E) [IsFiniteMeasure ρ] (κ : Kernel E Ω) [IsMarkovKernel κ]
    {t : W → E × Ω} (ht : Measurable t) (he : m.map t = ρ ⊗ₘ κ)
    {F : Precision.Sample Ω K → Y} (hf : Measurable F) :
    (m.prod (Heat.noise K)).map (fun p => ((t p.1).1,F ((t p.1).2,p.2))) =
      ρ ⊗ₘ generated κ F hf := by
  have hu : (Kernel.const E (Heat.noise K)).comap (Prod.fst : E × Ω → E) measurable_fst =
      Kernel.const (E × Ω) (Heat.noise K) := Kernel.ext fun _ => rfl

  rw [generated,Measure.compProd_map hf,← product_kernel,← Measure.compProd_assoc',
    hu,Measure.compProd_const,← he,prod_map_id m _ ht,
    Measure.map_map (by fun_prop) (ht.prodMap measurable_id),
    Measure.map_map (measurable_id.prodMap hf) (by fun_prop)]
  rfl

end

section
variable {Ω E I J K : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace Ω] [Nonempty Ω]
    [Fintype I] [Fintype J] [Fintype K]
    (μ : ProbabilityMeasure Ω) {s : Ω → E} (hs : Measurable s)
    {T : I × Fin 2 → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {A : J → Ω → ℝ} {B : K → Ω → ℝ}

def pinnedPost (s : Ω → E) : Kernel (E × Noise I) Ω where
  toFun p := Heat.post (condDistrib id s μ.toMeasure p.1) (table T) 1 p.2
  measurable' := by
    have he := measurable_image
      (P := fun p : E × Noise I => prior (condDistrib id s μ.toMeasure) p.1)
      ((condDistrib id s μ.toMeasure).comap Prod.fst measurable_fst) (fun _ => rfl)
      hT measurable_snd (F := fun _ => id) measurable_snd
    simp only [image,Measure.map_id] at he
    exact he

instance pinnedPost_markov :
    IsMarkovKernel (pinnedPost μ hT s) :=
  ⟨fun p => Heat.probability_post _ (measurable_table hT) one_pos p.2⟩

def retained (s : Ω → E) (T : I × Fin 2 → Ω → ℝ) (p : Precision.Sample Ω (I × Fin 2)) :=
  (s p.1,Precision.report T p)

omit [StandardBorelSpace Ω] [Nonempty Ω] [Fintype I] in
theorem measurable_retained {T : I × Fin 2 → Ω → ℝ} (hs : Measurable s)
    (ht : ∀ i, Measurable (T i)) : Measurable (retained s T) :=
  (hs.comp measurable_fst).prodMk (measurable_report ht)

def visibleLaw (s : Ω → E) (T : I × Fin 2 → Ω → ℝ) :=
  (μ.toMeasure.prod (Heat.noise (I × Fin 2))).map (retained s T)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
instance visibleLaw_finite : IsFiniteMeasure (visibleLaw μ s T) := by
  unfold visibleLaw
  infer_instance

include hs in
theorem visibleLaw_eq :
    visibleLaw μ s T = μ.toMeasure.map s ⊗ₘ
      generated (condDistrib id s μ.toMeasure) (Precision.report T) (measurable_report hT) :=
  generated_joint μ.toMeasure _ _ (hs.prodMk measurable_id)
    (compProd_map_condDistrib hs.aemeasurable measurable_id.aemeasurable).symm _

def triple (s : Ω → E) (T : I × Fin 2 → Ω → ℝ) (A : J → Ω → ℝ) (B : K → Ω → ℝ)
    (p : Precision.Sample Ω (I × Fin 2 ⊕ (J ⊕ K))) :=
  let z := retained s T (regroup p).1
  let w := blocks J K (Precision.report (two A B 1 1) (p.1,(regroup p).2))
  ((z,w.1),w.2)

include hs in
theorem triple_eq (hAB : ∀ u, Measurable (two A B 1 1 u)) :
    (μ.toMeasure.prod (Heat.noise (I × Fin 2 ⊕ (J ⊕ K)))).map (triple s T A B) =
      (visibleLaw μ s T ⊗ₘ generated (pinnedPost μ hT s)
        (blocks J K ∘ Precision.report (two A B 1 1))
        ((blocks J K).measurable.comp (measurable_report hAB))).map
          MeasurableEquiv.prodAssoc.symm := by
  have hh := posterior_pin μ hs measurable_id hT (pinnedPost μ hT s)
    (fun _ _ => by rw [Measure.map_id]; rfl)
  let P := μ.toMeasure.prod (Heat.noise (I × Fin 2))
  have hr : Measurable (fun p => (retained s T p,p.1)) :=
    (measurable_retained hs hT).prodMk measurable_fst
  have hm := preserving_regroup (K := I × Fin 2) (I := J ⊕ K) μ
  have ha := (blocks J K).measurable.comp (measurable_report hAB)
  have ht : Measurable fun q : Precision.Sample Ω (I × Fin 2) × ((J ⊕ K) → ℝ) =>
      (retained s T q.1,(blocks J K ∘ Precision.report (two A B 1 1)) (q.1.1,q.2)) :=
    ((measurable_retained hs hT).comp measurable_fst).prodMk
      (ha.comp (measurable_fst.fst.prodMk measurable_snd))
  have ht : Measurable fun q : Precision.Sample Ω (I × Fin 2) × ((J ⊕ K) → ℝ) =>
      (retained s T q.1,(blocks J K ∘ Precision.report (two A B 1 1)) (q.1.1,q.2)) :=
    ((measurable_retained hs hT).comp measurable_fst).prodMk
      (ha.comp (measurable_fst.fst.prodMk measurable_snd))
  rw [← generated_joint P (visibleLaw μ s T) _ hr hh ha,
    show P.prod (Heat.noise (J ⊕ K)) = _ from hm.map_eq.symm,
    Measure.map_map ht hm.measurable, Measure.map_map (by fun_prop) (ht.comp hm.measurable)]
  rfl

end

section

variable {Ω E I J K : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace E] [Nonempty E]
    [Fintype I] [Fintype J] [Fintype K]
    (μ : ProbabilityMeasure Ω) {s : Ω → E} {T : I × Fin 2 → Ω → ℝ}
    {A : J → Ω → ℝ} {B : K → Ω → ℝ}

theorem triple_le (hs : Measurable s) (hT : ∀ i, Measurable (T i))
    (hA : ∀ i, Measurable (scale A 1 i)) (hB : ∀ i, Measurable (scale B 1 i)) :
    excess ((μ.toMeasure.prod (Heat.noise (I × Fin 2 ⊕ (J ⊕ K)))).map (triple s T A B))
        measurable_fst ≤
      ∫⁻ e, ∫⁻ y, pairKL (Heat.post (condDistrib id s μ.toMeasure e) (table T) 1 y) A B
        ∂Heat.observed (condDistrib id s μ.toMeasure e) (table T) 1 ∂μ.toMeasure.map s := by

  have ht : ∀ u, Measurable (two A B 1 1 u) := measurable_elim hA hB
  have hh : StandardBorelSpace (Noise I) := by
    have : Countable (I × Fin 2) := inferInstance
    exact StandardBorelSpace.pi_countable
  have : StandardBorelSpace (E × Noise I) := StandardBorelSpace.prod
  let κ := pinnedPost μ hT s
  let d := generated κ _ ((blocks J K).measurable.comp (measurable_report ht))
  let a := generated κ _ (measurable_report hA)
  let b := generated κ _ (measurable_report hB)
  refine (excess_congr measurable_fst (triple_eq μ hs hT ht)).trans_le ?_
  refine (slice_le (visibleLaw μ s T) d a b).trans_eq ?_
  have he := measurable_kl d (a ×ₖ b)
  simp only [Kernel.prod_apply] at he
  rw [visibleLaw_eq μ hs hT, Measure.lintegral_compProd he]
  refine lintegral_congr fun e => ?_
  rw [generated_apply]
  refine lintegral_congr fun y => ?_
  unfold d a b
  rw [generated_apply,generated_apply,generated_apply,
    ← Measure.map_map (blocks J K).measurable (measurable_report ht)]
  rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
