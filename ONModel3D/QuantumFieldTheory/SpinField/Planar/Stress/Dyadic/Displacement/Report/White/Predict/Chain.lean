module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The information lost by a randomized observation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

variable {Ω B G D : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace G] [MeasurableSpace D]
    {P : Measure (Ω × B)} {μ : Measure Ω} {π : Measure B} {γ : Measure G}
    {y : Ω × G → D}

def observe (y : Ω × G → D) (p : (Ω × B) × G) : D × B :=
  (y (p.1.1, p.2), p.1.2)

def joint (P : Measure (Ω × B)) (γ : Measure G) (y : Ω × G → D) : Measure (D × B) :=
  (P.prod γ).map (observe y)

def total (P : Measure (Ω × B)) (γ : Measure G) (y : Ω × G → D) :
    Measure ((D × B) × Ω) :=
  (P.prod γ).map (fun p => (observe y p, p.1.1))

theorem measurable_observe (hy : Measurable y) : Measurable (observe (B := B) y) :=
  (hy.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    [IsProbabilityMeasure γ]

instance joint_prob (y : Ω × G → D) : IsProbabilityMeasure (joint P γ y) := by
  unfold joint
  infer_instance

instance total_prob (y : Ω × G → D) : IsProbabilityMeasure (total P γ y) := by
  unfold total
  infer_instance

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem joint_fst (γ : Measure G) [IsProbabilityMeasure γ]
    (hy : Measurable y) (hp : P.fst = μ) : (joint P γ y).fst = (μ.prod γ).map y := by
  rw [joint, Measure.fst, Measure.map_map measurable_fst (measurable_observe hy), ← hp]
  have he : (P.prod γ).map (Prod.map Prod.fst id) = P.fst.prod γ := by
    rw [← Measure.map_prod_map P γ measurable_fst measurable_id, Measure.map_id]
    rfl
  rw [← he, Measure.map_map hy (measurable_fst.prodMap measurable_id)]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Reconstruct the source from the report alone, ignoring the interior mark. -/
def reverse (μ : Measure Ω) (γ : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure γ] (y : Ω × G → D) : Kernel (D × B) Ω :=
  (condDistrib Prod.fst y (μ.prod γ)).comap Prod.fst measurable_fst

instance reverse_markov (y : Ω × G → D) : IsMarkovKernel (reverse (B := B) μ γ y) := by
  unfold reverse
  infer_instance

private theorem split_independent (μ : Measure Ω) (π : Measure B) (γ : Measure G)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    (hy : Measurable y) {f : (D × B) × Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f u ∂total (μ.prod π) γ y) =
      ∫⁻ u, f u ∂(((μ.prod γ).map y).prod π ⊗ₘ reverse μ γ y) := by
  have hm : Measurable (fun p : (Ω × B) × G => (observe y p, p.1.1)) :=
    (measurable_observe hy).prodMk measurable_fst.fst
  have hf' : Measurable (fun p : (Ω × B) × G => f (observe y p, p.1.1)) := hf.comp hm
  rw [total, lintegral_map hf hm, lintegral_prod _ hf'.aemeasurable,
    lintegral_prod_symm' _ (hf'.lintegral_prod_right' (ν := γ)),
    Measure.lintegral_compProd hf, lintegral_prod_symm' _ (hf.lintegral_kernel_prod_right' (κ := reverse μ γ y))]
  apply lintegral_congr
  intro b
  have hh : Measurable (fun p : D × Ω => f ((p.1,b),p.2)) :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hh' : Measurable (fun u : Ω × G => f ((y u,b),u.1)) :=
    hh.comp (hy.prodMk measurable_fst)
  have h := Measure.lintegral_compProd (μ := (μ.prod γ).map y)
    (κ := condDistrib Prod.fst y (μ.prod γ)) hh
  rw [compProd_map_condDistrib hy.aemeasurable measurable_fst.aemeasurable,
    lintegral_map hh (hy.prodMk measurable_fst),
    lintegral_prod _ hh'.aemeasurable] at h
  exact h

theorem total_independent (μ : Measure Ω) (π : Measure B) (γ : Measure G)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    (hy : Measurable y) :
    total (μ.prod π) γ y = ((μ.prod γ).map y).prod π ⊗ₘ reverse μ γ y := by
  ext s hs
  simpa only [lintegral_indicator hs, setLIntegral_one] using
    split_independent μ π γ hy ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)


/-- The entropy price of replacing the original source by an independent
posterior draw is at most the information drop of the observation. -/
theorem chain (P : Measure (Ω × B)) (μ : Measure Ω) (π : Measure B) (γ : Measure G)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    [IsProbabilityMeasure γ] (hy : Measurable y) :
    klDiv (joint P γ y) (((μ.prod γ).map y).prod π) +
      klDiv (total P γ y) (joint P γ y ⊗ₘ reverse μ γ y) ≤ klDiv P (μ.prod π) := by
  have hd : klDiv (total P γ y) (total (μ.prod π) γ y) ≤ klDiv P (μ.prod π) := by
    have hm : Measurable (fun p : (Ω × B) × G => (observe y p, p.1.1)) :=
      (measurable_observe hy).prodMk measurable_fst.fst
    refine (klDiv_map_le _ _ hm).trans ?_
    rw [← Measure.compProd_const, ← Measure.compProd_const (μ := μ.prod π),
      klDiv_compProd_left]
  rw [total_independent μ π γ hy] at hd
  have he : joint P γ y ⊗ₘ condDistrib (fun p => p.1.1) (observe y) (P.prod γ) =
      total P γ y :=
    compProd_map_condDistrib (measurable_observe hy).aemeasurable
      measurable_fst.fst.aemeasurable
  have h := klDiv_compProd_eq_add (joint P γ y) (((μ.prod γ).map y).prod π)
    (condDistrib (fun p => p.1.1) (observe y) (P.prod γ)) (reverse μ γ y)
  rw [he] at h
  exact h.symm.le.trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end
