module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Jensen

/-! Surface and seam terms in os/vector/activate.md (7).
The zero-field update resamples its own patch. Compare its activated
observable with the periodic zero-field law before completing the
field over the missing sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {β s h : ℝ} {Λ : Finset Site}
  {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T}

theorem update_resamples (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ResamplesWindow β Λ (updateLaw β Λ σ) := by
  intro F
  let G : C(SpinConfiguration N,ℝ) := ⟨_,continuous_resample β Λ (observe F)⟩
  exact (integral_updateLaw _ _ _ _).trans
    ((integral_resample_of_subset β (Finset.Subset.refl Λ) σ (observe F)).trans
      (integral_updateLaw β Λ σ G).symm)

theorem torus_resamples (β : ℝ) (N : ℕ+) (hi : Set.InjOn q (neighborhood Λ : Set Site)) :
    ResamplesWindow β Λ (torusState N β q) := by
  intro F
  have hj : Set.InjOn q (↑(neighborhood Λ ∪ Λ) : Set Site) := by
    rwa [Finset.union_eq_left.mpr (subset_neighborhood _)]
  exact integral_resample_torus _ hj F

theorem abs_coord_le (e : Fin N) (σ : Spin N) : |σ.val e| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere σ)

theorem patchTotal_le (e : Fin N) (hi : Set.InjOn q (Λ : Set Site)) (η : PeriodicConfig N T) :
    patchTotal e Λ (extendPeriod q η) ≤
      total e η + ((Fintype.card T : ℝ) - Λ.card) := by
  classical
  let O := Finset.univ \ Λ.image q
  have hc : (O.card : ℝ) = (Fintype.card T : ℝ) - Λ.card := by
    rw [show O = _ from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ _)),Finset.card_univ,
      Finset.card_image_of_injOn hi]
  have hl : -(O.card : ℝ) ≤ ∑ t ∈ O, (η t).val e := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one] using
      Finset.sum_le_sum (s := O) (fun t _ => (abs_le.mp (abs_coord_le e (η t))).1)
  have he : total e η = (∑ t ∈ O, (η t).val e) + patchTotal e Λ (extendPeriod q η) := by
    rw [total,← Finset.sum_sdiff (Finset.subset_univ (Λ.image q)),Finset.sum_image hi]
    rfl
  linarith

theorem tiltedBatch_le_field (e : Fin N) (hi : Set.InjOn q (Λ : Set Site))
    (A : Finset Site) (p : Fin k → Slot i j) (b : Site → Fin k → Bool)
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (∫ σ, tiltedBatch Λ A e p b s h σ ∂(torusState N β q).toMeasure) ≤
      Real.exp (h * ((Fintype.card T : ℝ) - Λ.card)) *
      (fieldFactor β q e h * ∫ σ, batch A p b s σ ∂(fieldState β q e h).toMeasure) := by
  have hc := continuous_tiltedBatch Λ A e p b s h
  have hb := continuous_batch A p b s
  rw [torusState,integral_periodLaw q _ hc,fieldState,integral_periodLaw q _ hb,integral_fieldLaw,
    mul_div_cancel₀ _ (fieldFactor_pos β q e h).ne',← integral_const_mul]
  have hg := (hb.comp (continuous_extendPeriod N q)).mul ((continuous_total e T).const_mul h).rexp
  refine integral_mono ((hc.comp (continuous_extendPeriod N q)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hg.const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro η
  change tiltedBatch Λ A e p b s h (extendPeriod q η) ≤ _ * (_ * _)
  rw [tiltedBatch,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (batch_nonneg _ _ _ hs _)
  rw [← Real.exp_add,← mul_add,add_comm ((Fintype.card T : ℝ) - Λ.card)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (patchTotal_le e hi η) hh)

def errorTerm (β : ℝ) (q : Site →+ T) (e : Fin N) (h : ℝ) (r : ℕ) : ℝ :=
  248 * |β| * ((box (r+1) \ box r).card : ℝ) +
    h * ((Fintype.card T : ℝ) - (box (r+1)).card) +
    h * ((Fintype.card T : ℝ) * magnetization (fieldState β q e h) e)

theorem compare_batch (β : ℝ) (r : ℕ)
    (hi : Set.InjOn q (neighborhood (box (r+1)) : Set Site)) (e : Fin N)
    (A : Finset Site) (p : Fin k → Slot i j) (b : Site → Fin k → Bool)
    (ha : ∀ a ∈ A, ∀ t : Fin k, a + (p t).1 ∈ box (r+1))
    (hs : 0 ≤ s) (hh : 0 ≤ h) (σ : SpinConfiguration N) :
    (∫ τ, tiltedBatch (box (r+1)) A e p b s h τ ∂(updateLaw β (box (r+1)) σ).toMeasure) ≤
      Real.exp (errorTerm β q e h r) *
        ∫ τ, batch A p b s τ ∂(fieldState β q e h).toMeasure := by
  have hn (τ : SpinConfiguration N) : 0 ≤ tiltedBatch (box (r+1)) A e p b s h τ :=
    mul_nonneg (batch_nonneg _ _ _ hs _) (Real.exp_pos _).le
  have hu := Infrared.integral_le_of_resamplesWindow r (update_resamples β _ σ)
    (torus_resamples β N hi) (continuous_tiltedBatch _ _ _ _ _ _ _) hn
    (depends_tiltedBatch _ _ _ _ _ _ _ ha)
  have he := tiltedBatch_le_field (β := β) e (hi.mono (subset_neighborhood _)) A p b hs hh
  rw [errorTerm,Real.exp_add,Real.exp_add,mul_assoc,mul_assoc]
  refine hu.trans (mul_le_mul_of_nonneg_left (he.trans ?_) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fieldFactor_le _ _ _ _)
    (integral_nonneg (batch_nonneg _ _ _ hs))) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
