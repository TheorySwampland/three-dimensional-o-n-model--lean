module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Entropy

/-! The fixed-table bounds of centerstep/transfer.md (4)–(5) hold for each
table of squared radii. Integrating the high-count bound costs no assumption
on the mixing law other than support in the unit box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open MeasureTheory Finset
open Moderate.Exchange (tableGain continuous_tableGain)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D τ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem integrable_box (hw : AEStronglyMeasurable w μ)
    (hb : ∀ᵐ z ∂μ, w z ∈ Set.Icc 0 1) {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun z => f (w z)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound (hf.comp_aestronglyMeasurable hw) C (hb.mono fun z hz => hC _ hz)

/-- The integrated version of the estimate with the actual pressure on
the right, allowing a random table of squared radii. -/
theorem integral_tail_cost (h : Network u v J D) (t : E → ℝ) (hw : AEStronglyMeasurable w μ)
    (hb : ∀ᵐ z ∂μ, w z ∈ Set.Icc 0 1) (K : ℝ) :
    2 * ∑ i, (∫ z, tail u v J t (w z) i K ∂μ) ≤
      (∫ z, tableGain u v J (fun e => 2 * t e) (w z) ∂μ) +
        Real.exp (price D 3) * Fintype.card V * Real.exp (-K) := by
  have hi (i : V) : Integrable (fun z => tail u v J t (w z) i K) μ :=
    integrable_box hw hb (continuous_tail h t i K)
  have hg : Integrable (fun z => tableGain u v J (fun e => 2 * t e) (w z)) μ :=
    integrable_box hw hb (continuous_tableGain h.strength _)
  let C := Real.exp (price D 3) * Fintype.card V * Real.exp (-K)
  have he := integral_mono_ae ((integrable_finsetSum univ fun i _ => hi i).const_mul 2)
    (hg.add (integrable_const C)) (hb.mono fun _ hz => tail_cost h t hz K)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_finsetSum univ fun i _ => hi i, integral_add hg
    (integrable_const C), integral_const, probReal_univ, one_smul] at he
  exact he

theorem integral_tail_small (h : Network u v J D) (hτ : τ ≤ 1 / 2) (ht : ∀ e, |t e| ≤ τ)
    (hw : AEStronglyMeasurable w μ) (hb : ∀ᵐ z ∂μ, w z ∈ Set.Icc 0 1) (K : ℝ) :
    ∑ i, (∫ z, tail u v J t (w z) i K ∂μ) ≤
      (4 * D * τ ^ 2 + Real.exp (price D 3) * Real.exp (-K)) * Fintype.card V := by
  have hi (i : V) : Integrable (fun z => tail u v J t (w z) i K) μ :=
    integrable_box hw hb (continuous_tail h t i K)
  have he := integral_mono_ae (integrable_finsetSum univ fun i _ => hi i)
    (integrable_const ((4 * D * τ ^ 2 + Real.exp (price D 3) * Real.exp (-K)) * Fintype.card V))
    (hb.mono fun _ hz => tail_small h hτ ht hz K)
  rw [integral_finsetSum univ fun i _ => hi i, integral_const, probReal_univ, one_smul] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
