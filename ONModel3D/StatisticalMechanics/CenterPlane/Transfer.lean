module

public import ONModel3D.StatisticalMechanics.CenterPlane.Ratio
public import ONModel3D.StatisticalMechanics.CenterPlane.Band

/-! A common plane-measurable ratio can be retained when arbitrarily many
known sites are adjoined. This is center-plane/diamond.md, formula (2),
using the finite changes of center-plane/short.md, lines 63–68. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {I : Set Site} {Z : SpinConfiguration N → ℝ}

theorem integral_predict_mul (μ : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N,ℝ)) (hm : Measurable[observed N (plane k)] Z)
    (hi : Integrable (⇑F * Z) μ.toMeasure) :
    (∫ σ, F σ * Z σ ∂μ.toMeasure) = ∫ σ, predict μ k F σ * Z σ ∂μ.toMeasure := by
  have he := condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable hi
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact (integral_condExp (observed_le N _)).symm.trans (integral_congr_ae he)

theorem integral_matches {F : C(SpinConfiguration N,ℝ)} {z : Ratio N k}
    (ha : AgreesOn μ.toMeasure ν.toMeasure (plane k)) (he : Matches μ ν k z.val F)
    (T : C(SpinConfiguration N,ℝ)) (hd : DependsOn (⇑T) (plane k)) :
    (∫ σ, T σ * F σ ∂μ.toMeasure) = ∫ σ, T σ * F σ ∂z.law ν := by
  have hm := measurable_observed T.continuous.measurable hd
  have hi : Integrable (⇑F * ⇑T) μ.toMeasure :=
    (F*T).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (⇑F * (⇑T * z.val)) ν.toMeasure := by
    rw [← mul_assoc]
    exact (z.integrable ν).bdd_mul (F*T).continuous.aestronglyMeasurable
      (Eventually.of_forall (F*T).norm_coe_le_norm)
  rw [Ratio.integral_law]
  calc
    _ = ∫ σ, F σ * T σ ∂μ.toMeasure := by simp only [mul_comm]
    _ = ∫ σ, predict μ k F σ * T σ ∂μ.toMeasure := integral_predict_mul μ F hm hi
    _ = ∫ σ, predict ν k F σ * (T σ * z.val σ) ∂μ.toMeasure := by
      apply integral_congr_ae
      filter_upwards [he] with σ hσ
      rw [hσ,Pi.mul_apply]
      ac_rfl
    _ = ∫ σ, predict ν k F σ * (T σ * z.val σ) ∂ν.toMeasure :=
      integral_eq_of_agreesOn ha ((measurable_predict ν k F).mul (hm.mul z.observed_val))
    _ = ∫ σ, F σ * (T σ * z.val σ) ∂ν.toMeasure :=
      (integral_predict_mul ν F (hm.mul z.observed_val) hj).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with σ
      ac_rfl

namespace Comparison

variable (c : Comparison β k μ ν)
include c

theorem matches_union {E : Finset Site} (hE : (E : Set Site) ⊆ plane k)
    (hD : (D : Set Site) ⊆ plane k) (hd : Disjoint D E)
    (h : ∀ y ∈ D, Known β k μ ν y) (g : Site → Rot N)
    (he : Matches μ ν k Z (front β k E g)) :
    Matches μ ν k Z (front β k (D ∪ E) g) := by
  induction D using Finset.induction_on with
  | empty => simpa only [Finset.empty_union] using he
  | @insert x D hx ih =>
    have hl : (D : Set Site) ⊆ plane k := fun _ hy => hD (Finset.mem_insert_of_mem hy)
    obtain ⟨hn,hde⟩ := Finset.disjoint_insert_left.mp hd
    rw [Finset.insert_union]
    exact c.insert_matches (fun _ hy => (Finset.mem_union.mp hy).elim (fun hz => hl hz)
      (fun hz => hE hz)) (hD (Finset.mem_insert_self _ _)) (by simp [hx,hn]) g
      (h x (Finset.mem_insert_self _ _)) (ih hl hde fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem upper_matches (hβ : 0 < β) (hI : I ⊆ plane k)
    (hh : ∀ y ∈ I, Known β k μ ν y) {E : Finset Site} (hE : (E : Set Site) ⊆ plane k)
    (hd : Disjoint I (E : Set Site)) (g : Site → Rot N) (z : Ratio N k)
    (he : Matches μ ν k z.val (front β k E g)) :
    AgreesOn (reweight μ.toMeasure (front β k E g)) (reweight (z.law ν) (front β k E g))
      (upper k I ∪ plane k) := by
  classical
  apply agreesOn_upper hβ hI
  intro D hD f
  let p (y : Site) := if y ∈ D then f y else g y
  have hde : Disjoint D E :=
    Finset.disjoint_left.mpr fun _ hy he' => Set.disjoint_left.mp hd (hD hy) he'
  have h₁ : front β k E p = front β k E g := by
    refine Finset.prod_congr rfl fun y hy => ?_
    simp only [p,ite_eq_right (show y ∉ D from fun h => Finset.disjoint_left.mp hde h hy)]
  have h₂ : front β k D p = front β k D f :=
    Finset.prod_congr rfl fun y hy => by simp only [p,ite_eq_left hy]
  have h₃ : front β k (D ∪ E) p = front β k D f * front β k E g := by
    rw [← h₁,← h₂]
    exact Finset.prod_union hde
  have hp := c.matches_union hE (hD.trans hI) hde (fun y hy => hh y (hD hy)) p
    (Z := z.val) (by rwa [h₁])
  rw [h₃] at hp
  intro T ht
  rw [integral_reweight (fun σ => (front_pos β k D f σ).le),
    integral_reweight (fun σ => (front_pos β k D f σ).le),
    integral_reweight (fun σ => (front_pos β k E g σ).le),
    integral_reweight (fun σ => (front_pos β k E g σ).le)]
  simpa only [ContinuousMap.mul_apply,mul_assoc] using integral_matches c.same hp T ht

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
