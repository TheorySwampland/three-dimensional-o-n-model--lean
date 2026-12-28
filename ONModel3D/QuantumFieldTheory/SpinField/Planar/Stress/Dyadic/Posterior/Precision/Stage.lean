module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.KL

/-! Sequential conditioning on two independent blocks of Gaussian observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision


variable {Ω K I : Type} [MeasurableSpace Ω] [Fintype K] [Fintype I]
    {T : K → Ω → ℝ} {S : I → Ω → ℝ}

def regroup (p : Sample Ω (K ⊕ I)) : Sample Ω K × (I → ℝ) :=
  ((p.1, p.2 ∘ Sum.inl), p.2 ∘ Sum.inr)

theorem preserving_regroup (μ : ProbabilityMeasure Ω) :
    MeasurePreserving (regroup (K := K) (I := I))
      (μ.toMeasure.prod (Heat.noise (K ⊕ I))) ((μ.toMeasure.prod (Heat.noise K)).prod (Heat.noise I)) :=
  (measurePreserving_prodAssoc μ.toMeasure (Heat.noise K) (Heat.noise I)).symm.comp
    ((MeasurePreserving.id μ.toMeasure).prod (noise_blocks K I))

theorem average_stage (μ : ProbabilityMeasure Ω) (hT : ∀ i, Measurable (T i))
    {F : Sample Ω K × (I → ℝ) → ℝ} {C : ℝ} (hf : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    Integrable (fun z => ∫ p, F ((p.1,z),p.2) ∂(post μ T z).prod (Heat.noise I))
      (Heat.observed μ.toMeasure (signal T) 1) ∧
    (∫ z, ∫ p, F ((p.1,z),p.2) ∂(post μ T z).prod (Heat.noise I)
      ∂Heat.observed μ.toMeasure (signal T) 1) =
      ∫ p, F (atOutput T (regroup p).1, (regroup p).2)
        ∂μ.toMeasure.prod (Heat.noise (K ⊕ I)) := by
  have hm : Measurable fun p : Sample Ω K × (I → ℝ) => F (atOutput T p.1,p.2) :=
    hf.comp (((measurable_atOutput hT).comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable (fun p : Sample Ω K × (I → ℝ) => F (atOutput T p.1,p.2))
      ((μ.toMeasure.prod (Heat.noise K)).prod (Heat.noise I)) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))
  let G := fun q : Sample Ω K => ∫ ξ, F (q,ξ) ∂Heat.noise I
  have hg : Measurable G := (hf.stronglyMeasurable.integral_prod_right' (ν := Heat.noise I)).measurable
  have he (z : K → ℝ) : (∫ p, F ((p.1,z),p.2) ∂(post μ T z).prod (Heat.noise I)) =
      ∫ x, G (x,z) ∂Heat.post μ.toMeasure (signal T) 1 z := by
    have hp := post_probability μ hT z
    refine integral_prod _ (Integrable.of_bound ?_ C
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _)))
    exact (hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
  have hg' : Integrable (fun p => G (p.1, report T p))
      (μ.toMeasure.prod (Heat.noise K)) := hi.integral_prod_left
  have ht := measurable_signal hT
  simp_rw [he]
  refine ⟨Heat.integrable_integral_post ht one_pos hg hg',
    (Heat.integral_read_eq_integral_post ht one_pos hg hg').symm.trans ?_⟩
  have hu := preserving_regroup (K := K) (I := I) μ
  have hv := integral_map hu.aemeasurable (f := fun p => F (atOutput T p.1,p.2))
    hm.aestronglyMeasurable
  rw [hu.map_eq] at hv
  exact (integral_prod _ hi).symm.trans hv

omit [MeasurableSpace Ω] in
theorem pdf_split (T : K → Ω → ℝ) (S : I → Ω → ℝ) (y : K → ℝ) (z : I → ℝ) (x : Ω) :
    Heat.pdf 1 (signal (Sum.elim T S) x) (Sum.elim y z) =
      Heat.pdf 1 (signal T x) y * Heat.pdf 1 (signal S x) z := by
  simp only [Heat.pdf, Fintype.prod_sum_type, signal, Sum.elim_inl, Sum.elim_inr]

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

def posteriorLaw (μ : ProbabilityMeasure Ω) (hT : ∀ u, Continuous (T u)) (z : K → ℝ) :
    ProbabilityMeasure Ω :=
  ⟨post μ T z, post_probability μ (fun i => (hT i).measurable) z⟩

theorem posterior_mean_split (μ : ProbabilityMeasure Ω) (hT : ∀ u, Continuous (T u))
    (hS : ∀ i, Continuous (S i)) (X : Ω → ℝ) (y : K → ℝ) (z : I → ℝ) :
    (∫ x, X x ∂post (posteriorLaw μ hT y) S z) =
      ∫ x, X x ∂post μ (Sum.elim T S) (Sum.elim y z) := by
  have ht := measurable_signal (fun i => (hT i).measurable)
  have hs := measurable_signal (fun i => (hS i).measurable)
  have ha (u : K ⊕ I) : Measurable (Sum.elim T S u) := by
    cases u with
    | inl i => exact (hT i).measurable
    | inr j => exact (hS j).measurable
  have he (F : Ω → ℝ) : (∫ x, F x ∂(posteriorLaw μ hT y).toMeasure) =
      (∫ x, F x * Heat.pdf 1 (signal T x) y ∂μ.toMeasure) /
        Heat.density μ.toMeasure (signal T) 1 y :=
    Heat.integral_post μ.toMeasure ht one_pos y F
  rw [post, post, Heat.integral_post _ hs one_pos, Heat.integral_post _ (measurable_signal ha) one_pos,
    Heat.density, he, he,
    div_div_div_cancel_right₀ (Heat.density_pos μ.toMeasure ht one_pos y).ne']
  simp only [Heat.density, pdf_split, mul_assoc (X _),
    mul_comm (Heat.pdf 1 (signal S _) z) (Heat.pdf 1 (signal T _) y)]

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
