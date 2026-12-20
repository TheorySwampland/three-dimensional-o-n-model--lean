module

public import ONModel3D.StatisticalMechanics.CenterPlane.Denominator
public import ONModel3D.StatisticalMechanics.CenterPlane.Cancel
public import ONModel3D.StatisticalMechanics.CenterPlane.Stationary
public import ONModel3D.StatisticalMechanics.LayerChain.Markov

/-! The one-sided comparison from center-plane/short.md, lines 46–61,
under uniqueness of the stationary Gibbs law. Only the reference law
is assumed stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def predict (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F : C(SpinConfiguration N,ℝ)) : SpinConfiguration N → ℝ :=
  μ.toMeasure[⇑F | observed N (plane k)]

theorem measurable_predict (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F : C(SpinConfiguration N,ℝ)) :
    Measurable[observed N (plane k)] (predict μ k F) :=
  stronglyMeasurable_condExp.measurable

theorem integrable_predict (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F : C(SpinConfiguration N,ℝ)) : Integrable (predict μ k F) μ.toMeasure :=
  integrable_condExp

structure Comparison (β : ℝ) (k : Fin 3) (μ ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  left : IsGibbsState β μ
  right : IsGibbsState β ν
  same : AgreesOn μ.toMeasure ν.toMeasure (plane k)
  mirror : Reflects k μ
  positive : Positive k μ
  stationary : IsTranslationInvariant ν
  unique : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν

theorem front_levels (β : ℝ) (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    DependsOn (⇑(front β k D g)) ({y : Site | y k = 1} ∪ plane k) := by
  apply depends_front
  intro y hy
  have he : y k = 0 := hD hy
  exact ⟨.inr (hD hy),.inl (by simp [he])⟩

theorem reflected_levels {F : C(SpinConfiguration N,ℝ)}
    (hd : DependsOn (⇑F) ({y : Site | y k = 1} ∪ plane k)) :
    DependsOn (⇑(reflected k F)) ({y : Site | y k = -1} ∪ plane k) := by
  intro σ τ he
  apply hd
  intro x hx
  apply he
  rcases hx with hx | hx
  · left
    change axisReflection k 0 x k = -1
    simp [axisReflection,show x k = 1 from hx]
  · right
    change axisReflection k 0 x k = 0
    simp [axisReflection,show x k = 0 from hx]

namespace Comparison

variable (c : Comparison β k μ ν)

include c

theorem reflects : Reflects k ν := reflects_of_unique k c.right c.unique

theorem gram_reference {F G : C(SpinConfiguration N,ℝ)}
    (hF : DependsOn (⇑F) ({y : Site | y k = 1} ∪ plane k))
    (hG : DependsOn (⇑G) ({y : Site | y k = 1} ∪ plane k)) :
    gram ν k F G =ᵐ[ν.toMeasure] predict ν k F * predict ν k G := by
  have h := LayerChain.three_layer_markov c.stationary c.right c.unique (reflected_levels hG) hF
  rw [mul_comm (reflected k G)] at h
  filter_upwards [h,c.reflects.condExp_reflected G] with σ hσ he
  rw [gram,hσ,Pi.mul_apply,he,mul_comm]
  rfl

theorem gram_front (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    let R := front β k D g
    ∀ᵐ σ ∂μ.toMeasure, gram μ k R R σ = (predict ν k R σ)^2 := by
  let R := front β k D g
  have hm : Measurable[observed N (plane k)] (gram ν k R R) :=
    stronglyMeasurable_condExp.measurable
  have hp := measurable_predict ν k R
  have he := (ae_iff_of_agreesOn c.same (measurableSet_eq_fun hm (hp.mul hp))).mpr
    (c.gram_reference (front_levels β hD g) (front_levels β hD g))
  filter_upwards [gram_front_eq c.left c.right c.same hD g,he] with σ hσ he'
  exact hσ.trans (he'.trans (sq _).symm)

theorem front_le (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    predict μ k (front β k D g) ≤ᵐ[μ.toMeasure] predict ν k (front β k D g) := by
  let R := front β k D g
  have hp : ∀ᵐ σ ∂ν.toMeasure, 0 < predict ν k R σ :=
    condExp_pos_of_continuous (μ := ν) (plane k) R (front_pos β k D g)
  have hq : ∀ᵐ σ ∂μ.toMeasure, 0 < predict ν k R σ :=
    (ae_iff_of_agreesOn c.same (measurableSet_lt measurable_const (measurable_predict ν k R))).mpr hp
  filter_upwards [sq_condExp_le_gram c.mirror c.positive (depends_front_half β hD g),
    c.gram_front hD g,hq] with σ hs he hpos
  exact le_of_sq_le_sq (hs.trans_eq he) hpos.le

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
