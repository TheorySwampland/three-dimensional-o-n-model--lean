module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Model

/-! # Averaging over identified finite Ising spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology

variable {V : Type} [Fintype V]

/-- Keeping only the spins constant along the arrows of a retraction. -/
def matchWeight (π : V → V) (σ : V → Bool) : ℝ :=
  ∏ i, (1 + sign (σ i) * sign (σ (π i)))

private def flip (a : V → Bool) : Equiv.Perm (V → Bool) where
  toFun σ := fun i => Bool.xor (σ i) (a i)
  invFun σ := fun i => Bool.xor (σ i) (a i)
  left_inv σ := by funext i; dsimp only; cases σ i <;> cases a i <;> rfl
  right_inv σ := by funext i; dsimp only; cases σ i <;> cases a i <;> rfl

theorem match_weight_formula (π : V → V) (σ : V → Bool) :
    matchWeight π σ = if σ ∘ π = σ then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases h : σ ∘ π = σ
  · rw [ite_eq_left h, matchWeight]
    have he (i : V) : sign (σ i) * sign (σ (π i)) = 1 := by
      rw [show σ (π i) = σ i from congrFun h i]
      cases σ i <;> simp [sign]
    simp only [he, one_add_one_eq_two, Finset.prod_const, Finset.card_univ]
  · rw [ite_eq_right h, matchWeight]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change σ (π i) ≠ σ i at hi
    cases ha : σ (π i) <;> cases hb : σ i <;> simp [ha, hb, sign] at hi ⊢

variable [DecidableEq V]

theorem match_weight_sum_pos (π : V → V) : 0 < ∑ σ, matchWeight π σ := by
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
  · rw [match_weight_formula]
    split <;> positivity
  · rw [match_weight_formula, ite_eq_left (show (fun _ => true) ∘ π = (fun _ => true) from rfl)]
    positivity

omit [DecidableEq V] in
private theorem flip_eq (π : V → V) (hp : ∀ i, π (π i) = π i) (σ τ : V → Bool) :
    matchWeight π (flip (σ ∘ π) τ) = matchWeight π τ := by
  unfold matchWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [flip, Equiv.coe_fn_mk, Function.comp_apply, hp i]
  cases τ i <;> cases τ (π i) <;> cases σ (π i) <;> simp [sign]

private theorem flip_sum (π : V → V) (hp : ∀ i, π (π i) = π i) (F : (V → Bool) → ℝ)
    (σ : V → Bool) :
    (∑ τ, matchWeight π τ * F (flip τ σ ∘ π)) = ∑ τ, matchWeight π τ * F τ := by
  rw [← Equiv.sum_comp (flip (σ ∘ π)) (fun τ => matchWeight π τ * F τ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [flip_eq π hp]
  by_cases ht : τ ∘ π = τ
  · congr 2
    funext i
    change Bool.xor (σ (π i)) (τ (π i)) = Bool.xor (τ i) (σ (π i))
    rw [show τ (π i) = τ i from congrFun ht i, Bool.xor_comm]
  · simp only [match_weight_formula, ite_eq_right ht, zero_mul]

theorem match_sum (π : V → V) (hp : ∀ i, π (π i) = π i) (F : (V → Bool) → ℝ) :
    (∑ τ, matchWeight π τ) * (∑ σ, F (σ ∘ π)) =
      (Fintype.card (V → Bool) : ℝ) * ∑ τ, matchWeight π τ * F τ := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ τ, ∑ σ, matchWeight π τ * F (flip τ σ ∘ π) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Finset.mul_sum]
      exact congrArg _ (Equiv.sum_comp (flip τ) (fun σ => F (σ ∘ π))).symm
    _ = _ := by rw [Finset.sum_comm]; simp only [flip_sum π hp F, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
