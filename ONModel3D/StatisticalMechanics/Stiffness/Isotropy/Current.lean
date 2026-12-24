module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Divergence
public import MaximalCorrelation.Definition

/-! The twist kernel under signed permutations of the sites. A bond whose
orientation is reversed contributes one lattice step and one sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState signedPermutation)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem skew_swap (hT : T.adjoint = -T) (u v : SpinSpace N) : ⟪T u, v⟫_ℝ = -⟪T v, u⟫_ℝ := by
  rw [skew_inner hT, real_inner_comm]

theorem integral_preserved {f : SpinConfiguration N → SpinConfiguration N}
    (hf : MeasurePreserving f ν.toMeasure ν.toMeasure) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : (∫ σ, F (f σ) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have h := integral_map hf.aemeasurable hF.aestronglyMeasurable
  rw [hf.map_eq] at h
  exact h.symm

variable {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤ}

/-- The step from the image of a base point to the new base point. -/
def reversal (ε : Fin 3 → ℤ) (l : Fin 3) : Site := if ε l = 1 then 0 else Pi.single l 1

theorem signedPermutation_add (x y : Site) : signedPermutation π ε (x + y) =
    signedPermutation π ε x + signedPermutation π ε y := by
  funext i
  simp [signedPermutation, mul_add]

theorem signedPermutation_single (l : Fin 3) :
    signedPermutation π ε (Pi.single (π l) 1) = Pi.single l (ε l) := by
  funext i
  by_cases h : i = l
  · subst i
    simp [signedPermutation]
  · simp [signedPermutation, h]

theorem current_turn (hT : T.adjoint = -T) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (l : Fin 3) (x : Site)
    (σ : SpinConfiguration N) : current β T (π l) x (σ ∘ signedPermutation π ε) =
      ε l * current β T l (signedPermutation π ε x - reversal ε l) σ := by
  unfold current reversal
  rw [Function.comp_apply, Function.comp_apply, signedPermutation_add, signedPermutation_single]
  rcases hε l with h | h
  · simp [h]
  · rw [h, ite_eq_right (by decide), sub_add_cancel, Pi.single_neg, ← sub_eq_add_neg,
      skew_swap hT]
    push_cast
    ring

theorem pairing_turn (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (l m : Fin 3) (x : Site) :
    pairing β ν T T (π l) (π m) x = ε l * ε m *
      pairing β ν T T l m (signedPermutation π ε x + (reversal ε l - reversal ε m)) := by
  rw [pairing, ← integral_preserved (hr.cubic π ε hε)
    (F := fun σ => current β T (π l) 0 σ * current β T (π m) x σ)
    ((continuous_current (π l) 0).mul (continuous_current (π m) x))]
  simp only [current_turn hT hε, mul_mul_mul_comm]
  rw [integral_const_mul, integral_currents hr.stationary]
  congr 2
  rw [show signedPermutation π ε 0 = 0 by funext i; simp [signedPermutation]]
  abel

theorem contact_turn (hr : IsReflectionPositiveState ν.toMeasure)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (l : Fin 3) : contact β ν T T (π l) = contact β ν T T l := by
  have hc (x y : Site) : Continuous fun σ : SpinConfiguration N => ⟪T (σ x).val, T (σ y).val⟫_ℝ :=
    (T.continuous.comp (continuous_site x)).inner (T.continuous.comp (continuous_site y))
  rw [contact, ← integral_preserved (hr.cubic π ε hε) (hc 0 (Pi.single (π l) 1))]
  simp only [Function.comp_apply, signedPermutation_single]
  rw [show signedPermutation π ε 0 = 0 by funext i; simp [signedPermutation]]
  rcases hε l with h | h
  · rw [h, contact]
  · rw [h, ← integral_contact hr.stationary l (-Pi.single l 1)]
    refine congrArg (β * ·) (integral_congr_ae (.of_forall fun σ => ?_))
    dsimp only
    rw [Pi.single_neg, neg_add_cancel, real_inner_comm]

/-- Covariance of the twist kernel, including its contact term. -/
theorem twist_turn (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (l m : Fin 3) (x : Site) :
    twist β ν T T (π l) (π m) x = ε l * ε m *
      twist β ν T T l m (signedPermutation π ε x + (reversal ε l - reversal ε m)) := by
  rw [twist_eq, twist_eq, pairing_turn hr hT hε, contact_turn hr hε, mul_sub]
  congr 1
  by_cases h : l = m
  · subst m
    have h₁ : (ε l : ℝ) * ε l = 1 := by rcases hε l with h | h <;> rw [h] <;> norm_num
    have h₂ : signedPermutation π ε x = 0 ↔ x = 0 := by
      refine ⟨fun h => funext fun i => ?_, fun h => by subst x; funext i; simp [signedPermutation]⟩
      have := congrFun h (π.symm i)
      simp only [signedPermutation, Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (by rcases hε (π.symm i) with h | h <;> simp [h])
    simp only [true_and, sub_self, add_zero, h₂, h₁, one_mul]
  · simp [h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
