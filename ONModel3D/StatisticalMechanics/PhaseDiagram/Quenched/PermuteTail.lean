module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Permutation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.TwoStep
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Shift

/-! The axis change for the two-step identity in continuity/marginal.md, lines 38–42,
and continuity/tail.md, lines 65–80. The conditional projection is pulled back
from the permuted law before the coordinate identities are combined. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory QuantumFieldTheory.SpinField.Critical.Tail

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem permSpins_cancel (e : Equiv.Perm (Fin 3)) (σ : SpinConfiguration N) :
    permSpins e.symm (permSpins e σ) = σ := by
  funext x
  exact congrArg σ ((permSiteEquiv e).apply_symm_apply x)

theorem exterior_permSpins (N : ℕ+) (e : Equiv.Perm (Fin 3)) :
    @Measurable _ _ (Joining.exterior N) (Joining.exterior N) (permSpins e) := by
  intro E hE
  refine ⟨(continuous_permSpins e).measurable hE.1, fun Λ σ τ h => ?_⟩
  apply hE.2 (permRegion e.symm Λ)
  intro x hx
  apply h
  intro hmem
  have hi := (mem_permRegion e.symm _).mpr hmem
  rw [show permSite e.symm (permSite e x) = x from (permSiteEquiv e).symm_apply_apply x] at hi
  exact hx hi

theorem permSpins_preserving (e : Equiv.Perm (Fin 3)) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    MeasurePreserving (permSpins e) μ.toMeasure (permLaw e μ).toMeasure :=
  ⟨(continuous_permSpins e).measurable, by rw [permLaw, ProbabilityMeasure.toMeasure_map]⟩

theorem P_permSpins (e : Equiv.Perm (Fin 3)) (μ : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N, ℝ)) :
    Joining.P (permLaw e μ) (F.comp ⟨_, continuous_permSpins e.symm⟩) ∘ permSpins e
      =ᵐ[μ.toMeasure] Joining.P μ F := by
  let G := F.comp ⟨_, continuous_permSpins e.symm⟩
  have hp := permSpins_preserving e μ
  have hi := (Joining.P_memLp (permLaw e μ) G).comp_measurePreserving hp
  have hs : StronglyMeasurable[Joining.exterior N] (Joining.P (permLaw e μ) G) :=
    stronglyMeasurable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (Joining.exterior_le N)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ _ _ => (hi.integrable (by norm_num)).integrableOn) ?_
    ((hs.comp_measurable (exterior_permSpins N e)).aestronglyMeasurable)
  intro E hE _
  have he : permSpins e ⁻¹' (permSpins e.symm ⁻¹' E) = E := by
    ext σ
    simp only [Set.mem_preimage, permSpins_cancel]
  have hem : MeasurableEmbedding (permSpins (N := N) e) :=
    (continuous_permSpins e).measurableEmbedding (Function.LeftInverse.injective (permSpins_cancel e))
  have hm (H : SpinConfiguration N → ℝ) :
      (∫ σ in E, H (permSpins e σ) ∂μ.toMeasure) =
        ∫ σ in permSpins e.symm ⁻¹' E, H σ ∂(permLaw e μ).toMeasure := by
    simpa only [he] using hp.setIntegral_preimage_emb hem H (permSpins e.symm ⁻¹' E)
  refine (hm _).trans ((Joining.P_integral _ G (exterior_permSpins N e.symm hE)).trans ?_)
  rw [← hm G]
  simp only [G, ContinuousMap.comp_apply, ContinuousMap.coe_mk, permSpins_cancel]

theorem two_step_all (hβ : 0 < β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (F : C(SpinConfiguration N, ℝ)) (x : Site) :
    Joining.P μ F ∘ shift (x + x) =ᵐ[μ.toMeasure] Joining.P μ F := by
  refine two_step_sum ht (fun j => ?_) x
  let e := Equiv.swap (0 : Fin 3) j
  let G := F.comp ⟨_, continuous_permSpins e.symm⟩
  let d := (Pi.single j 1 : Site) + Pi.single j 1
  have hd : permSite e (Layer.step + Layer.step) = d := by
    simp only [Layer.step, permSite_add, permSite_step, e, Equiv.swap_apply_left, d]
  have h₁ := two_step_first hβ (stationary_permLaw ht e) (gibbs_permLaw hg e) G
  have hp := P_permSpins e μ F
  have hm : MeasurePreserving (shift d) μ.toMeasure μ.toMeasure := ht d
  filter_upwards [hp, hm.quasiMeasurePreserving.tendsto_ae.eventually hp,
    (permSpins_preserving e μ).quasiMeasurePreserving.tendsto_ae.eventually h₁] with σ hσ hτ h
  change Joining.P μ F (shift d σ) = Joining.P μ F σ
  change Joining.P (permLaw e μ) G (shift (Layer.step + Layer.step) (permSpins e σ)) =
    Joining.P (permLaw e μ) G (permSpins e σ) at h
  rw [shift_permSpins, hd] at h
  exact hτ.symm.trans (h.trans hσ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
