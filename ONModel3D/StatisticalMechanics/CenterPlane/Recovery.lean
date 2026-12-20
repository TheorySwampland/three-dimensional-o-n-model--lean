module

public import ONModel3D.StatisticalMechanics.Recovery

/-! The single-bond recovery of StatisticalMechanics.Recovery for finite
measures satisfying the update only at the relevant site. This local form
allows weights on the initial plane in center-plane/diamond.md, lines 28–36. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {x y : Site} {U V : Set Site} {b : Site × Fin 3}

def UpdatesAt (β : ℝ) (μ : Measure (SpinConfiguration N)) (y : Site) : Prop :=
  ∀ F : C(SpinConfiguration N, ℝ), (∫ σ, F σ ∂μ) = ∫ σ, resample β {y} F σ ∂μ

theorem updatesAt_gibbs {ρ : ProbabilityMeasure (SpinConfiguration N)}
    (hg : IsGibbsState β ρ) (y : Site) : UpdatesAt β ρ.toMeasure y := by
  intro F
  rw [integral_update_of_gibbs hg {y}
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw]

variable {μ ν : Measure (SpinConfiguration N)}

theorem UpdatesAt.integral_numerator (hμ : UpdatesAt β μ y) (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, siteNumerator β y F σ ∂reweight μ (invSitePartition N β y)) = ∫ σ, F σ ∂μ := by
  rw [integral_reweight (invSitePartition_nonneg _ _), hμ F]
  apply integral_congr_ae
  filter_upwards with σ
  change resample β {y} F σ * sitePartition N β y σ * (sitePartition N β y σ)⁻¹ = _
  rw [mul_assoc, mul_inv_cancel₀ (sitePartition_pos _ _ σ).ne', mul_one]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem recover_reweighted (h : SingleExteriorBond U y x b) (hβ : 0 < β)
    (hμ : UpdatesAt β μ y) (hν : UpdatesAt β ν y) (hu : AgreesOn μ ν U) :
    AgreesOn (reweight μ (invSitePartition N β y)) (reweight ν (invSitePartition N β y))
      (insert x (U \ {y})) := by
  apply agreesOn_insert_of_products
  intro G hg
  apply congrFun
  apply (denseRange_bondTransform N hβ).equalizer
    (continuous_integral_spin_product _ G x) (continuous_integral_spin_product _ G x)
  funext f
  have he := hu _ (h.dependsOn_bondTest β hg f)
  rw [← hμ.integral_numerator, ← hν.integral_numerator] at he
  simp only [h.bondTest_identity β hg] at he
  exact he

theorem recover_site (h : SingleExteriorBond U y x b) (hβ : 0 < β)
    (hμ : UpdatesAt β μ y) (hν : UpdatesAt β ν y) (hu : AgreesOn μ ν U) :
    AgreesOn μ ν (insert x U) := by
  intro F hf
  rw [← hμ.integral_numerator, ← hν.integral_numerator]
  exact recover_reweighted h hβ hμ hν hu _ (h.dependsOn_numerator β hf)

theorem recover_region (hβ : 0 < β) (hu : AgreesOn μ ν U)
    (h : ∀ x ∈ V, x ∉ U → ∃ y b, SingleExteriorBond U y x b ∧
      UpdatesAt β μ y ∧ UpdatesAt β ν y) : AgreesOn μ ν V := by
  classical
  have he (S : Finset Site) (hs : (S : Set Site) ⊆ V) :
      AgreesOn μ ν ((S : Set Site) ∪ U) := by
    induction S using Finset.induction_on with
    | empty => simpa using hu
    | @insert x S _ ih =>
      rw [Finset.coe_insert, Set.insert_union]
      have hi := ih (fun _ hz => hs (Finset.mem_insert_of_mem hz))
      by_cases hx : x ∈ U
      · rwa [Set.insert_eq_of_mem (Set.mem_union_right _ hx)]
      obtain ⟨y, b, hb, hμ, hν⟩ := h x (hs (Finset.mem_insert_self _ _)) hx
      exact recover_site (hb.mono Set.subset_union_right) hβ hμ hν hi
  apply agreesOn_iff_observe.mpr
  intro S hs F
  exact (he S hs).observe_eq S Set.subset_union_left F

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
end
