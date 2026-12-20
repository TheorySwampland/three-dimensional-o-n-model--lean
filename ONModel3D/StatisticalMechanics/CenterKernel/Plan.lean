module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test

/-! Transport plans for the actual strip marginals, center-kernel/rigid.md,
lines 10–26 and center-kernel/latent.md, lines 38–63. The cost sums squared
Euclidean distances on sites without normalizing by the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}
    {π : ProbabilityMeasure (Pattern N S × Pattern N S)}

structure Plan (S : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (π : ProbabilityMeasure (Pattern N S × Pattern N S)) : Prop where
  left : π.toMeasure.map Prod.fst = μ.toMeasure.map (read S)
  right : π.toMeasure.map Prod.snd = ν.toMeasure.map (read S)

def distance (S : Finset Site) (σ τ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, ‖(σ x).val - (τ x).val‖^2

def squared (S : Finset Site) (z : Pattern N S × Pattern N S) : ℝ :=
  ∑ x : ↥S, ‖(z.1 x).val - (z.2 x).val‖^2

def transportSq (S : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  sInf {z | ∃ π : ProbabilityMeasure (Pattern N S × Pattern N S), Plan S μ ν π ∧
    z = ∫ p, squared S p ∂π.toMeasure}

theorem continuous_squared (S : Finset Site) : Continuous (squared (N := N) S) := by
  unfold squared
  fun_prop

theorem distance_fill (S : Finset Site) (ω : SpinConfiguration N)
    (z : Pattern N S × Pattern N S) :
    distance S (fillRegion S ω z.1) (fillRegion S ω z.2) = squared S z := by
  rw [distance,← Finset.sum_attach]
  simp only [squared,fillRegion,dite_eq_left (Subtype.property _),Finset.attach_eq_univ]

theorem Plan.integral_left (h : Plan S μ ν π) (ω : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Measurable F) (hd : DependsOn F (S : Set Site)) :
    (∫ z, F (fillRegion S ω z.1) ∂π.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  have hc : Measurable (fun z => F (fillRegion S ω z)) :=
    hf.comp (continuous_fill S ω).measurable
  rw [← integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable, h.left,
    integral_map (continuous_read S).measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun σ => hd fun x hx => by
    simp [fillRegion,read,show x ∈ S from hx])

theorem Plan.integral_right (h : Plan S μ ν π) (ω : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Measurable F) (hd : DependsOn F (S : Set Site)) :
    (∫ z, F (fillRegion S ω z.2) ∂π.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have hc : Measurable (fun z => F (fillRegion S ω z)) :=
    hf.comp (continuous_fill S ω).measurable
  rw [← integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable, h.right,
    integral_map (continuous_read S).measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun σ => hd fun x hx => by
    simp [fillRegion,read,show x ∈ S from hx])

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
