module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Definition

/-! The averaging kernel of a finite probability tree, for the conditional means of
positive/dominance.md and positive/creation.md. The kernel is stochastic, symmetric with
respect to the weights, and multiplicative in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree

open Finset

variable {Ω : Type} [Fintype Ω] (T : Tree Ω)
variable {E : Type} [AddCommGroup E] [Module ℝ E] {s t : ℕ}

theorem mass_pos (s : ℕ) (ω : Ω) : 0 < T.mass s ω :=
  sum_pos (fun ω' _ => T.pos ω') ⟨ω, by simp [(T.equiv s).refl ω]⟩

theorem mass_congr {ω ω' : Ω} (h : T.same s ω ω') : T.mass s ω = T.mass s ω' := by
  unfold mass
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨(T.equiv s).trans ((T.equiv s).symm h), (T.equiv s).trans h⟩

open scoped Classical in
/-- The kernel of the conditional mean. -/
def kernel (s : ℕ) (ω ω' : Ω) : ℝ := if T.same s ω ω' then (T.mass s ω)⁻¹ * T.weight ω' else 0

theorem kernel_nonneg (s : ℕ) (ω ω' : Ω) : 0 ≤ T.kernel s ω ω' := by
  unfold kernel
  split_ifs
  · exact mul_nonneg (inv_nonneg.2 (T.mass_pos s ω).le) (T.pos ω').le
  · exact le_rfl

theorem cond_apply (s : ℕ) (X : Ω → E) (ω : Ω) :
    T.cond s X ω = ∑ ω', T.kernel s ω ω' • X ω' := by
  simp only [cond, kernel, ite_smul, zero_smul, ← sum_filter, smul_sum, smul_smul]

theorem kernel_sum (s : ℕ) (ω : Ω) : ∑ ω', T.kernel s ω ω' = 1 := by
  simp only [kernel, ← sum_filter, ← mul_sum]
  exact inv_mul_cancel₀ (T.mass_pos s ω).ne'

theorem kernel_symm (s : ℕ) (ω ω' : Ω) :
    T.weight ω * T.kernel s ω ω' = T.weight ω' * T.kernel s ω' ω := by
  unfold kernel
  by_cases h : T.same s ω ω'
  · rw [ite_eq_left h, ite_eq_left ((T.equiv s).symm h), T.mass_congr h]
    ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((T.equiv s).symm h')]
    ring

theorem kernel_congr {ω ω' : Ω} (h : T.same s ω ω') (a : Ω) :
    T.kernel s ω a = T.kernel s ω' a := by
  have : T.same s ω a ↔ T.same s ω' a :=
    ⟨(T.equiv s).trans ((T.equiv s).symm h), (T.equiv s).trans h⟩
  unfold kernel
  rw [T.mass_congr h]
  by_cases k : T.same s ω' a
  · rw [ite_eq_left k, ite_eq_left (this.2 k)]
  · rw [ite_eq_right k, ite_eq_right (this.not.2 k)]

theorem kernel_comp (h : s ≤ t) (ω a : Ω) :
    ∑ ω', T.kernel s ω ω' * T.kernel t ω' a = T.kernel s ω a := by
  have key (ω' : Ω) : T.kernel s ω ω' * T.kernel t ω' a = T.kernel s ω a * T.kernel t a ω' := by
    by_cases h' : T.same t ω' a
    · have e := T.kernel_symm t ω' a
      have hs := T.anti h h'
      have i : T.same s ω ω' ↔ T.same s ω a :=
        ⟨fun k => (T.equiv s).trans k hs, fun k => (T.equiv s).trans k ((T.equiv s).symm hs)⟩
      by_cases k : T.same s ω a
      · simp only [kernel, k, i.2 k, ite_true] at e ⊢
        linear_combination (T.mass s ω)⁻¹ * e
      · simp only [kernel, k, i, ite_false, zero_mul]
    · have h'' : ¬ T.same t a ω' := fun k => h' ((T.equiv t).symm k)
      simp only [kernel, h', h'', ite_false, mul_zero]
  simp only [key, ← mul_sum, T.kernel_sum, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree
end
