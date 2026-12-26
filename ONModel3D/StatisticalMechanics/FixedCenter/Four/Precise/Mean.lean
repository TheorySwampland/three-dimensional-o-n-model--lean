module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Reading

/-! Bounded measurable functions of records and the tower identity between two
adapted families of read sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record
open Moderate.Variance (Tame)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {I κ : Type} {H F G : (I → Spin N) → ℝ}
  {Q Q' : (I → Spin N) → Finset I}

theorem tame_mul (hF : Tame F) (hG : Tame G) : Tame fun σ => F σ * G σ := by
  obtain ⟨M,hM⟩ := hF.2
  obtain ⟨B,hB⟩ := hG.2
  refine ⟨hF.1.mul hG.1, M * B, fun σ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM σ) (hB σ) (abs_nonneg _) ((abs_nonneg _).trans (hM σ))

theorem tame_sub (hF : Tame F) (hG : Tame G) : Tame fun σ => F σ - G σ := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add (hG.const_mul (-1))

theorem tame_sum (s : Finset κ) {f : κ → (I → Spin N) → ℝ} (hf : ∀ i, Tame (f i)) :
    Tame fun σ => ∑ i ∈ s, f i σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Variance.tame_const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- A quantity determined by the actual projections observed up to this history. -/
def Observed (a b : Fin N) (Q : (I → Spin N) → Finset I) (F : (I → Spin N) → ℝ) : Prop :=
  ∀ σ τ : I → Spin N, (∀ i ∈ Q σ, spinProj a b (σ i) = spinProj a b (τ i)) → F τ = F σ

theorem Observed.mono (h : Observed a b Q F) (hs : ∀ σ, Q σ ⊆ Q' σ) :
    Observed a b Q' F := fun σ τ he => h σ τ fun i hi => he i (hs σ hi)

theorem Observed.mul (hF : Observed a b Q F) (hG : Observed a b Q G) :
    Observed a b Q fun σ => F σ * G σ :=
  fun σ τ he => congrArg₂ (· * ·) (hF σ τ he) (hG σ τ he)

theorem Observed.comp (hF : Observed a b Q F) (f : ℝ → ℝ) :
    Observed a b Q fun σ => f (F σ) := fun σ τ he => congrArg f (hF σ τ he)

variable [Fintype I]

theorem tame_continuous (hF : Continuous F) : Tame F :=
  ⟨hF.measurable, exists_bound hF⟩

theorem mean_sub (hH : Continuous H) (hF : Tame F) (hG : Tame G) :
    mean H (fun σ => F σ - G σ) = mean H F - mean H G := by
  simp only [mean_eq_integral]
  exact integral_sub (hF.integrable hH) (hG.integrable hH)

theorem mean_sum (hH : Continuous H) (s : Finset κ) {f : κ → (I → Spin N) → ℝ}
    (hf : ∀ i, Tame (f i)) : mean H (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, mean H (f i) := by
  simp only [mean_eq_integral]
  exact integral_finsetSum s fun i _ => (hf i).integrable hH

variable [DecidableEq I]

theorem tame_levels (h : Levels Q) {f : Finset I → (I → Spin N) → ℝ}
    (hf : ∀ S, Continuous (f S)) : Tame fun σ => f (Q σ) σ := by
  simp only [level_sum f]
  exact tame_sum _ fun S =>
    tame_mul ⟨measurable_level h S, 1, fun σ => abs_level_le σ⟩ (tame_continuous (hf S))

theorem tower (hab : a ≠ b) (hH : Continuous H) (hF : Continuous F)
    (hQ : Adapted a b Q) (h : Levels Q) (hQ' : Adapted a b Q') (h' : Levels Q')
    (hs : ∀ σ, Q σ ⊆ Q' σ) (hG : Tame G) (ho : Observed a b Q G) :
    mean H (fun σ => G σ * look hab H F (Q σ) σ) =
      mean H (fun σ => G σ * look hab H F (Q' σ) σ) := by
  obtain ⟨M,hM⟩ := hG.2
  rw [mean_adapted_look hab hH hF hQ h ho hG.1 hM,
    mean_adapted_look hab hH hF hQ' h' (ho.mono hs) hG.1 hM]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
