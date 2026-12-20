module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Squeeze

/-! The same finite positive sign law dominates both the actual and
free-boundary sign laws in the order of Boolean assignments. A crossing
bond only contributes to the positive-boundary energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def freeBond (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) (e : LatticeBond) : ℝ :=
  if e.1 ∈ Λ ∧ target e ∈ Λ then bondValue N e (assign u σ b) else 0

theorem freeFactor_energy (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    freeFactor u β σ b = Real.exp (β * ∑ e ∈ incidentBonds Λ, freeBond u σ b e) := by
  let η := signs u (fun i => σ i.val) b
  change Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪field Λ 0 η e.1,field Λ 0 η (target e)⟫_ℝ) = _
  refine congrArg (fun z => Real.exp (β*z)) (Finset.sum_congr rfl ?_)
  intro e _
  by_cases hi : e.1 ∈ Λ <;> by_cases hj : target e ∈ Λ <;>
    simp [freeBond,hi,hj,bondValue_apply,assign,fillRegion,field,η]

theorem freeBond_order (u : Spin N) (σ : SpinConfiguration N)
    (b c : Assignment Λ) (e : LatticeBond) :
    freeBond u σ b e + bondValue N e (assign u (positive u σ) c) ≤
      freeBond u σ (b ⊓ c) e + bondValue N e (assign u (positive u σ) (b ⊔ c)) := by
  have hh (x) : height u (σ x) ≤ height u (positive u σ x) :=
    (le_abs_self _).trans_eq (height_abs u (σ x)).symm
  have hi := height_assign (projection_positive u σ).symm hh b c e.1
  have hj := height_assign (projection_positive u σ).symm hh b c (target e)
  unfold freeBond
  split
  · simp only [bond_assign,hi.1,hi.2,hj.1,hj.2]
    linarith only [pair_rearrange (height u (assign u σ b e.1)) (height u (assign u σ b (target e)))
      (height u (assign u (positive u σ) c e.1)) (height u (assign u (positive u σ) c (target e)))]
  · rename_i h
    simp only [zero_add,bond_assign,add_le_add_iff_left]
    rcases not_and_or.mp h with h | h
    · rw [assign_out _ _ c h,assign_out _ _ (b ⊔ c) h,hj.2]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (height_upper u _)
    · rw [assign_out _ _ c h,assign_out _ _ (b ⊔ c) h,hi.2]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (height_upper u _)

theorem freeFactor_order (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N)
    (b c : Assignment Λ) :
    freeFactor u β σ b * factor u β (positive u σ) c ≤
      freeFactor u β σ (b ⊓ c) * factor u β (positive u σ) (b ⊔ c) := by
  simp only [freeFactor_energy,factor_energy,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hβ
  simp only [Pressure.energy_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => freeBond_order u σ b c e

def Below (p q : Assignment Λ → ℝ) : Prop :=
  ∀ F : Assignment Λ → ℝ, Monotone F → (∑ b, F b * p b) ≤ ∑ b, F b * q b

theorem chance_below (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N) :
    Below (Λ := Λ) (chance u β σ) (chance u β (positive u σ)) := by
  intro F hf
  have hh (x) : height u (σ x) ≤ height u (positive u σ x) :=
    (le_abs_self _).trans_eq (height_abs u (σ x)).symm
  simp only [chance,← mul_div_assoc,← Finset.sum_div]
  exact (div_le_div_iff₀ (mass_pos _ _ _ _) (mass_pos _ _ _ _)).mpr
    (ordered_weighted_sums (factor_pos _ _ _) (factor_pos _ _ _)
      (factor_order hβ (projection_positive u σ).symm hh) hf)

theorem freeChance_below (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N) :
    Below (Λ := Λ) (freeChance u β σ) (chance u β (positive u σ)) := by
  intro F hf
  simp only [freeChance,chance,← mul_div_assoc,← Finset.sum_div]
  exact (div_le_div_iff₀ (freeMass_pos _ _ _ _) (mass_pos _ _ _ _)).mpr
    (ordered_weighted_sums (freeFactor_pos _ _ _) (factor_pos _ _ _)
      (freeFactor_order u hβ σ) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
