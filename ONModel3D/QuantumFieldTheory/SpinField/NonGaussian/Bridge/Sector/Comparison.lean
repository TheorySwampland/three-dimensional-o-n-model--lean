module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Factorial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Holding

/-! Comparison for continuous finite-graph bridge recursions. The stopping
alternative is allowed at arbitrary vertices. The factorial majorant
removes the residual after an increasing number of jumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open Filter

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

omit [Fintype I] in
theorem update_le (q : I → ℝ) (a : I) {t : ℝ} (ht : t ≤ q a) :
    Function.update q a t ≤ q := by
  intro i
  by_cases h : i = a
  · subst i
    rw [Function.update_self]
    exact ht
  · rw [Function.update_of_ne h]

/-- A bounded subsolution with nonpositive stopping values is bounded by
the remainder at each finite number of steps. -/
theorem le_tailBound {F : I → (I → ℝ) → ℝ} (hc : ∀ a, Continuous (F a))
    {Q : I → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ q, 0 ≤ q → q ≤ Q → ∀ a, F a q ≤ C)
    (hs : ∀ q, 0 ≤ q → q ≤ Q → ∀ a, F a q ≤ 0 ∨ F a q ≤
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, F j (Function.update q a t))
    (n : ℕ) {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ Q) (a : I) :
    F a q ≤ tailBound g C n q := by
  induction n generalizing q a with
  | zero =>
    rw [tailBound_zero]
    exact hb q hq hQ a
  | succ n ih =>
    rcases hs q hq hQ a with h | h
    · exact h.trans (tailBound_nonneg g hC (n + 1) hq)
    refine h.trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (tailBound_step g hC n hq a))
    have hu := continuous_section q a
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on (show 0 ≤ q a from hq a)
        (((hc j).comp hu).intervalIntegrable _ _)
        (((continuous_tailBound g C n).comp hu).intervalIntegrable _ _) ?_)
      (g.jump_nonneg a j)
    exact fun t ht => ih (update_nonneg hq a ht.1) ((update_le q a ht.2).trans hQ) j

/-- A comparison principle on the box of all possible remaining times.
No global smallness of the couplings is required. -/
theorem subsolution_nonpos {F : I → (I → ℝ) → ℝ} (hc : ∀ a, Continuous (F a))
    {Q : I → ℝ} (hQ : 0 ≤ Q)
    (hs : ∀ q, 0 ≤ q → q ≤ Q → ∀ a, F a q ≤ 0 ∨ F a q ≤
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, F j (Function.update q a t))
    (a : I) : F a Q ≤ 0 := by
  have hc' : Continuous fun q => ∑ i, |F i q| :=
    continuous_finsetSum _ fun i _ => (hc i).abs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := Q)).bddAbove_image hc'.continuousOn
  have hb (q : I → ℝ) (hq : 0 ≤ q) (h : q ≤ Q) (i : I) : F i q ≤ max C 0 :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |F j q|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
        ((hC ⟨q,⟨hq,h⟩,rfl⟩).trans (le_max_left _ _)))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_tailBound g (max C 0) Q)
    (fun n => le_tailBound g hc (le_max_right _ _) hb hs n hQ le_rfl a)

/-- Compare two recursions after canceling their terminal terms. -/
theorem compare {F G : I → (I → ℝ) → ℝ} (hf : ∀ a, Continuous (F a))
    (hg : ∀ a, Continuous (G a)) {Q : I → ℝ} (hQ : 0 ≤ Q)
    (hs : ∀ q, 0 ≤ q → q ≤ Q → ∀ a, F a q ≤ G a q ∨ F a q - G a q ≤
      (∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, F j (Function.update q a t)) -
        ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, G j (Function.update q a t))
    (a : I) : F a Q ≤ G a Q := by
  refine sub_nonpos.mp (subsolution_nonpos g (F := fun j q => F j q - G j q)
    (fun j => (hf j).sub (hg j)) hQ ?_ a)
  intro q hq h a
  rcases hs q hq h a with he | he
  · exact .inl (sub_nonpos.mpr he)
  right
  rw [← Finset.sum_sub_distrib] at he
  refine he.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← mul_sub,intervalIntegral.integral_sub _ _]
  · exact ((hf j).comp (continuous_section q a)).intervalIntegrable _ _
  · exact ((hg j).comp (continuous_section q a)).intervalIntegrable _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
