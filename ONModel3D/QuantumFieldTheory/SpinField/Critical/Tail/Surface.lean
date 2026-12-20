module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Transfer
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! The two-copy boundary cost in continuity/tail.md.
Apply the one-window estimate to the first update, then to the
second copy tested against the first periodic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Layer (Pair)
open scoped ENNReal NNReal Topology

variable {N : ℕ+}

variable {β : ℝ} {ρ : ProbabilityMeasure (Pair N)}

namespace PairGibbs

private def updateFirst (ρ : ProbabilityMeasure (Pair N)) (β : ℝ) (Λ : Finset Site) :
    Measure (Pair N) :=
  (ρ.toMeasure ⊗ₘ (specification N β Λ).comap Prod.fst measurable_fst).map
    (fun p => (p.2,p.1.2))

private theorem integral_updateFirst (ρ : ProbabilityMeasure (Pair N)) (β : ℝ) (Λ : Finset Site)
    {F : Pair N → ℝ} (hc : Continuous F) :
    (∫ p, F p ∂updateFirst ρ β Λ) =
      ∫ p, ∫ σ, F (σ,p.2) ∂(updateLaw β Λ p.1).toMeasure ∂ρ.toMeasure := by
  let g : Pair N × SpinConfiguration N → Pair N := fun p => (p.2,p.1.2)
  have hg : Continuous g := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  rw [updateFirst,integral_map hg.measurable.aemeasurable hc.aestronglyMeasurable]
  exact Measure.integral_compProd (μ := ρ.toMeasure)
    (κ := (specification N β Λ).comap Prod.fst measurable_fst) (f := fun p => F (g p))
    ((hc.comp hg).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem integral_first (h : PairGibbs β ρ) (Λ : Finset Site)
    {F : Pair N → ℝ} (hc : Continuous F) :
    (∫ p, F p ∂ρ.toMeasure) =
      ∫ p, ∫ σ, F (σ,p.2) ∂(updateLaw β Λ p.1).toMeasure ∂ρ.toMeasure := by
  have he : ρ.toMeasure = updateFirst ρ β Λ := by
    have : IsFiniteMeasure (updateFirst ρ β Λ) := by unfold updateFirst; infer_instance
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro f g
    have hf : Continuous fun p : Pair N => f p.1 * g p.2 :=
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
    rw [integral_updateFirst _ _ _ hf]
    refine (h.first Λ f.toContinuousMap g.toContinuousMap).trans ?_
    apply integral_congr_ae
    filter_upwards with p
    rw [integral_mul_const]
    exact congrArg (· * g p.2) (integral_updateLaw β Λ p.1 f.toContinuousMap).symm
  exact (congrArg (fun μ => ∫ p, F p ∂μ) he).trans (integral_updateFirst ρ β Λ hc)

theorem integral_second (h : PairGibbs β ρ) (Λ : Finset Site)
    {G : SpinConfiguration N → ℝ} (hc : Continuous G) :
    (∫ p, G p.2 ∂ρ.toMeasure) =
      ∫ p, ∫ σ, G σ ∂(updateLaw β Λ p.2).toMeasure ∂ρ.toMeasure := by
  have he := h.second Λ 1 ⟨G,hc⟩
  simp only [ContinuousMap.one_apply,one_mul] at he
  refine he.trans (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun p => (integral_updateLaw β Λ p.2 ⟨G,hc⟩).symm

private theorem update_le_periodic {r k : ℕ}
    (hi : Set.InjOn (dyadicProjection k) (neighborhood (box (r+1)) : Set Site))
    (σ : SpinConfiguration N) {G : SpinConfiguration N → ℝ}
    (hc : Continuous G) (hn : ∀ τ, 0 ≤ G τ) (hl : DependsOn G (box (r+1) : Set Site)) :
    (∫ τ, G τ ∂(updateLaw β (box (r+1)) σ).toMeasure) ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        ∫ τ, G τ ∂(torusState N β (dyadicProjection k)).toMeasure :=
  Infrared.integral_le_of_resamplesWindow r (Activation.update_resamples β _ σ)
    (Activation.torus_resamples β N hi) hc hn hl

theorem surface (h : PairGibbs β ρ) : Layer.SurfaceBound β ρ := by
  refine ⟨496 * |β|,?_⟩
  intro r k hi F hc hn hl
  let Λ := box (r+1)
  let μ := torusState N β (dyadicProjection k)
  let c := Real.exp (248 * |β| * ((Λ \ box r).card : ℝ))
  let G := fun τ => ∫ σ, F (σ,τ) ∂μ.toMeasure
  let H := fun p : Pair N => ∫ σ, F (σ,p.2) ∂(updateLaw β Λ p.1).toMeasure
  let A : C(Pair N,ℝ) := ⟨_,hc.comp continuous_swap⟩
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun τ =>
    tendsto_integral_joint (continuous_id.tendsto τ) (tendsto_const_nhds (x := μ)) A
  have hh : Continuous H := continuous_iff_continuousAt.mpr fun p =>
    tendsto_integral_joint (continuous_snd.tendsto p)
      (((continuous_updateLaw N β Λ).comp continuous_fst).tendsto p) A
  have h1 (p : Pair N) : H p ≤ c * G p.2 := by
    have ht : Continuous (fun σ => F (σ,p.2)) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact update_le_periodic hi p.1 ht (fun _ => hn _) fun _ _ he =>
      hl _ _ (fun x hx => ⟨he x hx,rfl⟩)
  have h2 (p : Pair N) : (∫ σ, G σ ∂(updateLaw β Λ p.2).toMeasure) ≤
      c * ∫ σ, G σ ∂μ.toMeasure := by
    apply update_le_periodic hi p.2 hg (fun _ => integral_nonneg fun _ => hn _)
    intro σ τ he
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ =>
      hl _ _ (fun x hx => ⟨rfl,he x hx⟩))
  have hv : Continuous fun p : Pair N => ∫ σ, G σ ∂(updateLaw β Λ p.2).toMeasure := by
    have hu : Continuous fun p : Pair N => resample β Λ (⟨G,hg⟩ : C(SpinConfiguration N,ℝ)) p.2 :=
      (continuous_resample _ _ _).comp continuous_snd
    exact hu.congr fun p => (integral_updateLaw β Λ p.2 ⟨G,hg⟩).symm
  have hm : (∫ p, G p.2 ∂ρ.toMeasure) ≤ c * ∫ σ, G σ ∂μ.toMeasure := by
    rw [h.integral_second Λ hg]
    refine (integral_mono (hv.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _) h2).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  have hp : (∫ p, F p ∂Layer.periodic N β k) = ∫ τ, G τ ∂μ.toMeasure :=
    integral_prod_symm F (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hc2 : Real.exp (496 * |β| * ((box (r+1) \ box r).card : ℝ)) = c * c := by
    unfold c Λ
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hp,hc2,mul_assoc,h.integral_first Λ hc]
  have hi' : Integrable (fun p : Pair N => G p.2) ρ.toMeasure :=
    (hg.comp continuous_snd).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hh.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi'.const_mul c) h1).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le

end PairGibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail
end
