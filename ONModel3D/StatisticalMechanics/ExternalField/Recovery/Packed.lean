module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Residual

/-! Disjoint translates of the residual factorize in a Gibbs state in
the field. The windows contain the interaction range of each update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (window)
open XY.Current (Packing packing)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {Λ S : Finset Site}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_residual_shift (hμ : IsFieldGibbs β e h μ) (Λ : Finset Site)
    (F : C(Pattern N S,ℝ)) (a : Site) (G : C(SpinConfiguration N, ℝ))
    (he : ∀ σ η, G (fillRegion (move a Λ) σ η) = G σ) :
    (∫ σ, residual β e h Λ F (shift a σ) * G σ ∂μ.toMeasure) = 0 := by
  let D := (observe F).comp ⟨_,continuous_shift a⟩
  let H := (D - ⟨_,continuous_fieldResample β e h (move a Λ) D⟩) * G
  have hH (σ) : residual β e h Λ F (shift a σ) * G σ = H σ := by
    simp only [H,residual,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
      fieldResample_shift,D,ContinuousMap.comp_apply]
  simp only [hH]
  rw [← integral_fieldResample hμ (move a Λ) H]
  simp only [H,fieldResample_centered D G _ (he _),integral_zero]

theorem packed_product (hμ : IsFieldGibbs β e h μ) (Λ : Finset Site)
    (F : C(Pattern N S,ℝ)) (P : Packing (window Λ S)) (n : ℕ)
    (b c : ℝ) (J : Finset (Fin (P.count n))) :
    (∫ σ, ∏ i ∈ J, (b + c * residual β e h Λ F (shift (P.shift n i) σ)) ∂μ.toMeasure)
      = b ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let a := P.shift n
    let Z := residual β e h Λ F
    let G : C(SpinConfiguration N,ℝ) := ⟨fun σ => ∏ j ∈ J, (b + c * Z (shift (a j) σ)),
      continuous_finsetProd _ fun j _ => continuous_const.add
        (continuous_const.mul (Z.continuous.comp (continuous_shift _)))⟩
    have he (σ η) : G (fillRegion (move (a i) Λ) σ η) = G σ := by
      apply Finset.prod_congr rfl
      intro j hj
      refine congrArg (fun z => b + c * z) (residual_depends β e h Λ F ?_)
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
    have hz := integral_residual_shift hμ Λ F (a i) G he
    have hi₁ := integrable_test μ G
    have hi₂ : Integrable (fun σ => Z (shift (a i) σ) * G σ) μ.toMeasure :=
      ((Z.continuous.comp (continuous_shift (a i))).mul G.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (∫ σ, Z (shift (a i) σ) * G σ ∂μ.toMeasure) = 0 at hz
    simp_rw [Finset.prod_insert hi]
    change (∫ σ, (b + c * Z (shift (a i) σ)) * G σ ∂μ.toMeasure) = _
    simp_rw [add_mul,mul_assoc]
    rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,integral_const_mul,hz,
      mul_zero,add_zero,Finset.card_insert_of_notMem hi,pow_succ']
    exact congrArg (b * ·) ih

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
