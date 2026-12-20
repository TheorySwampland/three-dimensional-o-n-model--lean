module

public import ONModel3D.StatisticalMechanics.SingleSite

/-! Recover an adjacent spin from a region where the two Gibbs laws agree,
then enlarge the region by any collection of such spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x y : Site} {U V : Set Site} {b : Site × Fin 3}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def testIntegral (ρ : Measure (SpinConfiguration N)) [IsFiniteMeasure ρ] :
    C(SpinConfiguration N,ℝ) →L[ℝ] ℝ := by
  let T : C(SpinConfiguration N,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∫ σ, F σ ∂ρ
      map_add' := fun F G => integral_add
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c F => integral_smul c F }
  exact T.mkContinuous (ρ.real Set.univ) fun F =>
    (norm_integral_le_of_norm_le_const (μ := ρ) (Eventually.of_forall F.norm_coe_le_norm)).trans_eq
      (mul_comm _ _)

theorem continuous_integral_spin_product (ρ : Measure (SpinConfiguration N)) [IsFiniteMeasure ρ]
    (G : C(SpinConfiguration N,ℝ)) (x : Site) :
    Continuous fun f : C(Spin N,ℝ) => ∫ σ, G σ * f (σ x) ∂ρ :=
  (testIntegral ρ).continuous.comp (continuous_const.mul
    (ContinuousMap.compCLM ℝ ℝ (⟨_,continuous_apply x⟩ : C(SpinConfiguration N,Spin N))).continuous)

/-- Before restoring the integration site, the two laws reweighted by the
reciprocal partition function agree with the missing spin inserted. -/
theorem SingleExteriorBond.recover_reweighted (h : SingleExteriorBond U y x b)
    (hβ : 0 < β) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hu : AgreesOn μ.toMeasure ν.toMeasure U) :
    AgreesOn (reweight μ.toMeasure (invSitePartition N β y))
      (reweight ν.toMeasure (invSitePartition N β y)) (insert x (U \ {y})) := by
  apply agreesOn_insert_of_products
  intro G hg
  apply congrFun
  apply (denseRange_bondTransform N hβ).equalizer
    (continuous_integral_spin_product _ G x) (continuous_integral_spin_product _ G x)
  funext f
  have he := hu _ (h.dependsOn_bondTest β hg f)
  rw [← integral_siteNumerator hμ y,← integral_siteNumerator hν y] at he
  simp only [h.bondTest_identity β hg] at he
  exact he

theorem SingleExteriorBond.recover (h : SingleExteriorBond U y x b)
    (hβ : 0 < β) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hu : AgreesOn μ.toMeasure ν.toMeasure U) : AgreesOn μ.toMeasure ν.toMeasure (insert x U) := by
  intro F hf
  rw [← integral_siteNumerator hμ y,← integral_siteNumerator hν y]
  exact h.recover_reweighted hβ hμ hν hu _ (h.dependsOn_numerator β hf)

/-- A whole new layer may be recovered at once. For each finite test we
insert the needed sites successively, using only bonds from the old layer. -/
theorem recover_region (hβ : 0 < β) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hu : AgreesOn μ.toMeasure ν.toMeasure U)
    (h : ∀ x ∈ V, x ∉ U → ∃ y b, SingleExteriorBond U y x b) :
    AgreesOn μ.toMeasure ν.toMeasure V := by
  classical
  have he (S : Finset Site) (hs : (S : Set Site) ⊆ V) :
      AgreesOn μ.toMeasure ν.toMeasure ((S : Set Site) ∪ U) := by
    induction S using Finset.induction_on with
    | empty => simpa using hu
    | @insert x S _ ih =>
      rw [Finset.coe_insert,Set.insert_union]
      have hi := ih (fun _ hz => hs (Finset.mem_insert_of_mem hz))
      by_cases hx : x ∈ U
      · rwa [Set.insert_eq_of_mem (Set.mem_union_right _ hx)]
      obtain ⟨y,b,hb⟩ := h x (hs (Finset.mem_insert_self _ _)) hx
      exact (hb.mono Set.subset_union_right).recover hβ hμ hν hi
  apply agreesOn_iff_observe.mpr
  intro S hs F
  exact (he S hs).observe_eq S Set.subset_union_left F

end QFTModel.ONModel3D.StatisticalMechanics
end
