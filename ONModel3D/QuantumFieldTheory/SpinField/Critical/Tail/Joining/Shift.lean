module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Projection

/-! A lattice shift preserves exterior measurability in both directions.
For a stationary law, conditional expectation therefore commutes with
the shift on every continuous observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open Set

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

@[simp] theorem shift_cancel (v : Site) (σ : SpinConfiguration N) :
    shift (-v) (shift v σ) = σ := by
  funext x
  simp [shift]

theorem shift_commute (u v : Site) (σ : SpinConfiguration N) :
    shift u (shift v σ) = shift v (shift u σ) := by
  funext x
  simp only [shift,add_left_comm]

theorem shift_embedding (N : ℕ+) (v : Site) :
    MeasurableEmbedding (shift (N := N) v) :=
  (continuous_shift v).measurableEmbedding (Function.LeftInverse.injective (shift_cancel v))

theorem exterior_shift (N : ℕ+) (v : Site) :
    @Measurable _ _ (exterior N) (exterior N) (shift v) := by
  intro E hE
  refine ⟨(continuous_shift v).measurable hE.1,fun Λ σ τ h => ?_⟩
  apply hE.2 (move (-v) Λ)
  intro x hx
  apply h
  intro hx'
  exact hx (by simpa using (mem_move (-v) (v+x)).mpr hx')

theorem P_integral (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ))
    {E : Set (SpinConfiguration N)} (hE : MeasurableSet[exterior N] E) :
    (∫ σ in E, P μ F σ ∂μ.toMeasure) = ∫ σ in E, F σ ∂μ.toMeasure :=
  setIntegral_condExp (exterior_le N) (F.continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)) hE

theorem P_shift (ht : IsTranslationInvariant μ) (v : Site) (F : C(SpinConfiguration N,ℝ)) :
    P μ (translate v F) =ᵐ[μ.toMeasure] (P μ F) ∘ shift v := by
  have h : MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := ht v
  have hi := (P_memLp μ F).comp_measurePreserving h
  have hs : StronglyMeasurable[exterior N] (P μ F) := stronglyMeasurable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (exterior_le N)
    ((translate v F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ _ _ => (hi.integrable (by norm_num)).integrableOn) ?_
    ((hs.comp_measurable (exterior_shift N v)).aestronglyMeasurable)
  intro E hE _
  have he : shift v ⁻¹' (shift (-v) ⁻¹' E) = E := by
    ext σ
    simp
  have hm (G : SpinConfiguration N → ℝ) :
      (∫ σ in E, G (shift v σ) ∂μ.toMeasure) = ∫ σ in shift (-v) ⁻¹' E, G σ ∂μ.toMeasure := by
    simpa only [he] using h.setIntegral_preimage_emb (shift_embedding N v) G (shift (-v) ⁻¹' E)
  exact (hm _).trans ((P_integral μ F (exterior_shift N (-v) hE)).trans (hm F).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
