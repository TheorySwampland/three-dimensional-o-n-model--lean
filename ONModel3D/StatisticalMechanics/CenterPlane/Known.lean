module

public import ONModel3D.StatisticalMechanics.CenterPlane.Comparison

/-! The equality case of the normal comparison in center-plane/short.md,
lines 56–68. Equality of ordinary means implies equality conditionally,
since the normal ratios are ordered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {I : Set Site} {Z : SpinConfiguration N → ℝ}

def Known (β : ℝ) (k : Fin 3) (μ ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) : Prop :=
  ∀ u : Rot N, (∫ σ, normalWeight β k x u σ ∂μ.toMeasure) =
    ∫ σ, normalWeight β k x u σ ∂ν.toMeasure

def Matches (μ ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (Z : SpinConfiguration N → ℝ) (F : C(SpinConfiguration N,ℝ)) : Prop :=
  predict μ k F =ᵐ[μ.toMeasure] Z * predict ν k F

theorem depends_normalWeight (β : ℝ) (hx : x ∈ plane k) (u : Rot N) :
    DependsOn (⇑(normalWeight β k x u)) ({y : Site | y k = 1} ∪ plane k) := by
  have hd : (({x} : Finset Site) : Set Site) ⊆ plane k := by simpa using hx
  simpa only [front_singleton] using front_levels β hd (fun _ => u)

namespace Comparison

variable (c : Comparison β k μ ν)
include c

theorem normal_le (hx : x ∈ plane k) (u : Rot N) :
    predict μ k (normalWeight β k x u) ≤ᵐ[μ.toMeasure] predict ν k (normalWeight β k x u) := by
  have hd : (({x} : Finset Site) : Set Site) ⊆ plane k := by simpa using hx
  simpa only [front_singleton] using c.front_le hd (fun _ => u)

theorem predict_eq (hx : x ∈ plane k) (hh : Known β k μ ν x) (u : Rot N) :
    predict μ k (normalWeight β k x u) =ᵐ[μ.toMeasure] predict ν k (normalWeight β k x u) := by
  let F := normalWeight β k x u
  have hm := measurable_predict ν k F
  have hj := (integrable_iff_of_agreesOn c.same hm).mpr (integrable_predict ν k F)
  have hi := integrable_predict μ k F
  have hp : 0 ≤ᵐ[μ.toMeasure] predict ν k F - predict μ k F :=
    (c.normal_le hx u).mono fun _ hs => sub_nonneg.mpr hs
  have hz : (∫ σ, (predict ν k F - predict μ k F) σ ∂μ.toMeasure) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hj hi, integral_eq_of_agreesOn c.same hm]
    unfold predict F
    rw [integral_condExp (observed_le N _),integral_condExp (observed_le N _),hh u,sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae hp (hj.sub hi)).mp hz).mono
    fun _ he => (sub_eq_zero.mp he).symm

theorem normal_sq (hx : x ∈ plane k) (hh : Known β k μ ν x) (u : Rot N) :
    let F := normalWeight β k x u
    ∀ᵐ σ ∂μ.toMeasure, (predict μ k F σ)^2 = gram μ k F F σ := by
  have hd : (({x} : Finset Site) : Set Site) ⊆ plane k := by simpa using hx
  have he := c.gram_front hd (fun _ => u)
  simp only [front_singleton] at he
  filter_upwards [he,c.predict_eq hx hh u] with σ he' hh'
  exact (congrArg (· ^ 2) hh').trans he'.symm

theorem insert_matches (hD : (D : Set Site) ⊆ plane k)
    (hx : x ∈ plane k) (hn : x ∉ D) (g : Site → Rot N)
    (hh : Known β k μ ν x) (h : Matches μ ν k Z (front β k D g)) :
    Matches μ ν k Z (front β k (insert x D) g) := by
  let F := normalWeight β k x (g x)
  let R := front β k D g
  have hl := condExp_normalWeight_mul_front c.left c.mirror c.positive
    hD hx hn g (g x) (c.normal_sq hx hh (g x))
  have hr : predict ν k (F * R) =ᵐ[ν.toMeasure]
      (predict ν k F ∘ turn D g) * predict ν k R :=
    condExp_normalWeight_mul_front_of_gram c.right c.reflects hD hx hn g (g x)
      (c.gram_reference (depends_normalWeight β hx _) (front_levels β hD _))
  have hm := (measurable_predict ν k F).comp (measurable_turn_observed (plane k) D g)
  have hr' := (ae_iff_of_agreesOn c.same (measurableSet_eq_fun (measurable_predict ν k (F*R))
    (hm.mul (measurable_predict ν k R)))).mpr hr
  have hq : QuasiMeasurePreserving (turn D g) μ.toMeasure μ.toMeasure :=
    ⟨(continuous_turn D g).aemeasurable,(map_turn_equivalent c.left D g).1⟩
  rw [front_insert _ _ hn]
  refine EventuallyEq.trans hl ?_
  have he := (hq.ae_eq_comp (c.predict_eq hx hh (g x))).mul h
  refine he.trans ?_
  filter_upwards [hr'] with σ hs
  unfold F R at hs
  simp only [Pi.mul_apply,hs,mul_left_comm]

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
