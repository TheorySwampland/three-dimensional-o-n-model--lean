module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

/-! A single colour can be observed without assigning any sign of
the other colour. The same pair of cuts as in the reset estimate
therefore dominates its entire push-forward measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Filter
open Delete.Bond (Sample)
open Exclusion.Detection (plain source)
open scoped ENNReal

variable {ι Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} {A : Finset Site}
  {t L : ℕ} {p : Pair} {M : ℝ}

theorem source_fst (p : Pair) :
    (source p).map Prod.fst = (fieldMeasure p).toMeasure := by
  have hp : plain.toMeasure.map Prod.fst = vacuum := Delete.Bond.map_spin ..
  ext S hs
  change (plain.toMeasure.withDensity _).map _ S =
    vacuum.withDensity (ENNReal.ofReal ∘ p.source) S
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← hp]
  exact (setLIntegral_map hs p.source_measurable.ennreal_ofReal measurable_fst).symm

/-- The reading only uses the indicated real coordinate on A. -/
def Single (A : Finset Site) (a : Fin 2) (F : SpinConfiguration 2 → Ω) : Prop :=
  Measurable F ∧ ∀ σ τ : SpinConfiguration 2,
    (∀ x ∈ A, (σ x).val a = (τ x).val a) → F σ = F τ

private theorem uncolored {a : Fin 2} {F : SpinConfiguration 2 → Ω}
    (hf : Single A a F) {D : Set Ω} (hd : MeasurableSet D) :
    ∃ b : Fin 2, Delete.Uncolored A b (Prod.fst ⁻¹' (F ⁻¹' D)) := by
  obtain ⟨b,hb⟩ := exists_ne a
  refine ⟨b,⟨measurable_fst (hf.1 hd),?_⟩⟩
  intro ω ξ _ h _ _
  exact iff_of_eq (congrArg (· ∈ D) (hf.2 ω.1 ξ.1 fun x hx => h x hx a hb.symm))

theorem single_bound (Ω : Type*) [MeasurableSpace Ω]
    (ht : Current.BoundedTwist) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ {t L : ℕ} {A : Finset Site} {p : Pair},
      64*t ≤ L → A ⊆ box L \ box (8*t) →
      Exclusion.Detection.Trim.Support p t L → Exclusion.Detection.Trim.cost p t L ≤ M →
      ∀ {a : Fin 2} {F : SpinConfiguration 2 → Ω}, Single A a F →
      (fieldMeasure p).toMeasure.map F ≤ ENNReal.ofReal C • vacuum.map F := by
  obtain ⟨C,hC,hcut⟩ := Exclusion.Detection.Trim.bond ht
  obtain ⟨U,hU,hrestore⟩ := Delete.return_bound ht
  refine ⟨C*M*U,by positivity,?_⟩
  intro t L A p hL ha hs hm a F hf
  refine Measure.le_iff.mpr fun D hD => ?_
  let E : Set Sample := Prod.fst ⁻¹' (F ⁻¹' D)
  obtain ⟨b,he⟩ := uncolored hf hD
  have hd := hcut hs (he.local_event.mono (Finset.coe_subset.mpr ha))
  have hr : (Exclusion.Detection.Trim.raw t L).toMeasure.real E ≤ U * plain.toMeasure.real E :=
    hrestore hs.positive hL ha he
  have h : (source p).real E ≤ C*M*U * plain.toMeasure.real E := by
    rw [mul_assoc (C*M)]
    exact hd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le) hr
      measureReal_nonneg (mul_pos hC hM).le)
  have hp : plain.toMeasure.map Prod.fst = vacuum := Delete.Bond.map_spin ..
  unfold E at h
  rw [← map_measureReal_apply measurable_fst (hf.1 hD), source_fst,
    ← map_measureReal_apply measurable_fst (hf.1 hD), hp,
    ← map_measureReal_apply hf.1 hD, ← map_measureReal_apply hf.1 hD] at h
  rw [smul_apply,smul_eq_mul]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*M*U), ofReal_measureReal,
    ofReal_measureReal] at h'
  exact h'

variable {N : ι → ℕ} {P : ι → Pair} {s : ℝ}

/-- Each application may use a different length and observable.
It suffices that the physical scale lies between the same two cuts. -/
theorem single_eventual (Ω : Type*) [MeasurableSpace Ω]
    (ht : Current.BoundedTwist)
    (hr : ∃ M > (0 : ℝ), ∀ᶠ i in l, ∃ t L : ℕ, 64*t ≤ L ∧
      sites s (N i) ⊆ box L \ box (8*t) ∧ Exclusion.Detection.Trim.Support (P i) t L ∧
      Exclusion.Detection.Trim.cost (P i) t L ≤ M) :
    ∃ C > (0 : ℝ), ∀ᶠ i in l, ∀ {a : Fin 2} {F : SpinConfiguration 2 → Ω},
      Single (sites s (N i)) a F →
        (fieldMeasure (P i)).toMeasure.map F ≤ ENNReal.ofReal C • vacuum.map F := by
  obtain ⟨_,hM,h⟩ := hr
  obtain ⟨C,hC,hbound⟩ := single_bound Ω ht hM
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨t,L,hL,ha,hs,hm⟩ := hi
  exact hbound hL ha hs hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
