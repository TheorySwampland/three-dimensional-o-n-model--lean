module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Surface
public import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! A resampling residual has mean zero against every function of the
exterior. Disjoint translates give exact factorization of the packed
first-order insertions used in the surface comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (Packing packing)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ S : Finset Site}

def window (Λ S : Finset Site) := neighborhood Λ ∪ S

def residual (β : ℝ) (Λ : Finset Site) (F : C(Pattern N S,ℝ)) :
    C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => observe F σ - resample β Λ (observe F) σ,
    (observe F).continuous.sub (continuous_resample β Λ (observe F))⟩

theorem residual_depends (β : ℝ) (Λ : Finset Site) (F : C(Pattern N S,ℝ)) :
    DependsOn (residual β Λ F) (window Λ S : Set Site) := by
  intro σ τ h
  have he : ∀ i ∈ neighborhood Λ, σ i = τ i := fun i hi => h i (Finset.mem_union_left _ hi)
  have hg : ∀ i ∈ S, σ i = τ i := fun i hi => h i (Finset.mem_union_right _ hi)
  have hf : observe F σ = observe F τ := congrArg F (funext fun i => hg i i.property)
  have ht (η : Pattern N Λ) :
      observe F (fillRegion Λ σ η) = observe F (fillRegion Λ τ η) := by
    apply congrArg F
    funext i
    simp only [fillRegion,hg i i.property]
  simp only [residual,ContinuousMap.coe_mk,hf,resample,finiteExpectation,
    weight_eq_of_neighborhood he,ht]

theorem integral_residual_shift (hμ : IsGibbsState β μ) (Λ : Finset Site)
    (F : C(Pattern N S,ℝ)) (a : Site) {G : SpinConfiguration N → ℝ}
    (hc : Continuous G)
    (he : ∀ σ η, G (fillRegion (move a Λ) σ η) = G σ) :
    (∫ σ, residual β Λ F (shift a σ) * G σ ∂μ.toMeasure) = 0 := by
  let H : C(SpinConfiguration N, ℝ) := ⟨fun σ => residual β Λ F (shift a σ) * G σ,
    ((residual β Λ F).continuous.comp (continuous_shift a)).mul hc⟩
  let D := (observe F).comp ⟨_,continuous_shift a⟩
  have hz (σ) : resample β (move a Λ) H σ = 0 := by
    have hr (τ) : H τ = (D τ - resample β (move a Λ) D τ) * G τ := by
      simp only [H,residual,ContinuousMap.coe_mk,resample_shift,D,ContinuousMap.comp_apply]
    unfold resample finiteExpectation
    simp only [hr,he]
    simp_rw [mul_right_comm _ (G σ),integral_mul_const]
    rw [integral_centered,zero_mul,zero_div]
  change (∫ σ, H σ ∂μ.toMeasure) = 0
  rw [integral_update_of_gibbs hμ (move a Λ)
    (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw,hz,integral_zero]

theorem packed_product (hμ : IsGibbsState β μ) (Λ : Finset Site)
    (F : C(Pattern N S,ℝ)) (P : Packing (window Λ S)) (n : ℕ)
    (b c : ℝ) (J : Finset (Fin (P.count n))) :
    (∫ σ, ∏ i ∈ J, (b + c * residual β Λ F (shift (P.shift n i) σ)) ∂μ.toMeasure)
      = b ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let a := P.shift n
    let Z := residual β Λ F
    let G (σ : SpinConfiguration N) := ∏ j ∈ J, (b + c * Z (shift (a j) σ))
    have hc : Continuous G := continuous_finsetProd _ fun j _ =>
      continuous_const.add (continuous_const.mul (Z.continuous.comp (continuous_shift _)))
    have he (σ η) : G (fillRegion (move (a i) Λ) σ η) = G σ := by
      apply Finset.prod_congr rfl
      intro j hj
      refine congrArg (fun z => b + c * z) (residual_depends β Λ F ?_)
      intro x hx
      have hn : a j + x ∉ move (a i) Λ := by
        intro hm
        obtain ⟨y,hy,hxy⟩ := Finset.mem_map.mp hm
        have hw : y ∈ window Λ S := Finset.mem_union_left _ (subset_neighborhood Λ hy)
        have hm' : a j + x ∈ move (a i) (window Λ S) :=
          Finset.mem_map.mpr ⟨y,hw,hxy⟩
        exact Finset.disjoint_left.mp (P.disjoint n (show i ≠ j by rintro rfl; contradiction))
          hm' ((mem_move _ x).mpr hx)
      exact dite_eq_right hn
    have hz := integral_residual_shift hμ Λ F (a i) hc he
    have hi₁ := hc.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
    have hi₂ : Integrable (fun σ => Z (shift (a i) σ) * G σ) μ.toMeasure :=
      ((Z.continuous.comp (continuous_shift (a i))).mul hc).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (∫ σ, Z (shift (a i) σ) * G σ ∂μ.toMeasure) = 0 at hz
    simp_rw [Finset.prod_insert hi]
    change (∫ σ, (b + c * Z (shift (a i) σ)) * G σ ∂μ.toMeasure) = _
    simp_rw [add_mul,mul_assoc]
    rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,integral_const_mul,hz,
      mul_zero,add_zero,Finset.card_insert_of_notMem hi,pow_succ']
    exact congrArg (b * ·) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
