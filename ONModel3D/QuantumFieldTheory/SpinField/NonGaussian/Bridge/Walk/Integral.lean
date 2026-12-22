module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Tail

/-! Completing the last stay. Any continuous nonnegative reading
satisfying the first-step identity has the indicated path integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

def last (T : I → (I → ℝ) → ℝ) : Reading I := fun a => hold a (lift T a)

def integral (T : I → (I → ℝ) → ℝ) := series g (last T)

theorem measurable_last {T : I → (I → ℝ) → ℝ} (ht : ∀ a, Continuous (T a)) (a : I) :
    Measurable (last T a) := measurable_hold a (lift_measurable ht a)

theorem integral_eq {Q : I → ℝ} {T F : I → (I → ℝ) → ℝ}
    (ht : ∀ a, Continuous (T a)) (hf : ∀ a, Continuous (F a))
    (hnt : ∀ a q, 0 ≤ q → q ≤ Q → 0 ≤ T a q)
    (hnf : ∀ a q, 0 ≤ q → q ≤ Q → 0 ≤ F a q)
    (hs : ∀ a q, 0 ≤ q → q ≤ Q → F a q =
      (∫ t in (0 : ℝ)..q a, T a (Function.update q a t)) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, F j (Function.update q a t))
    (a : I) (h : History I) (hh : 0 ≤ h 0) (hQ : h 0 ≤ Q) :
    integral g T a h = ENNReal.ofReal (F a (h 0)) := by
  refine series_eq g (measurable_last ht) hf ?_ a h hh hQ
  intro i u hu hl
  have hv (j : I) (t : ℝ) (hm : t ∈ Set.Icc 0 (u 0 i)) :
      0 ≤ F j (Function.update (u 0) i t) :=
    hnf j _ (record_nonneg hu hm.1) ((record_le hm.2).trans hl)
  have hw (t : ℝ) (hm : t ∈ Set.Icc 0 (u 0 i)) : 0 ≤ T i (Function.update (u 0) i t) :=
    hnt i _ (record_nonneg hu hm.1) ((record_le hm.2).trans hl)
  have hz : 0 ≤ u 0 i := hu i
  rw [step_real g hf i u hu (fun j q h₀ h₁ => hnf j q h₀ (h₁.trans hl)),
    lift,hs i _ hu hl,ENNReal.ofReal_add (intervalIntegral.integral_nonneg hz hw)
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (g.jump_nonneg _ _) (intervalIntegral.integral_nonneg hz (hv j)))]
  exact congrArg (· + _) (hold_real i (ht i) u hu
    (fun q h₀ h₁ => hnt i q h₀ (h₁.trans hl))).symm

/-- Stop only at a specified endpoint. The table argument is read
after the last stay, even if the word is a singleton. -/
def stop (b : I) (f : (I → ℝ) → ℝ) (i : I) (q : I → ℝ) : ℝ :=
  if i = b then f q else 0

omit [Fintype I] in
theorem stop_continuous (b : I) {f : (I → ℝ) → ℝ} (hc : Continuous f) (i : I) :
    Continuous (stop b f i) := by
  unfold stop
  by_cases hi : i = b
  · simpa only [hi,ite_true] using hc
  · simp only [ite_eq_right hi]
    exact continuous_const

theorem stop_source {h : History I} (hh : 0 ≤ h 0) (a b : I) :
    integral g (stop b (vacuum g)) a h = ENNReal.ofReal (source g (h 0) a b) := by
  refine integral_eq g (stop_continuous b (continuous_vacuum g))
    (F := fun i q => source g q i b) (fun i => continuous_source g i b) ?_
    (fun i q _ _ => source_nonneg g q i b) ?_ a h hh le_rfl
  · intro i q _ _
    unfold stop
    split
    · exact (vacuum_pos _ _).le
    · exact le_rfl
  · intro i q hq _
    rw [source_step g q hq]
    by_cases hi : i = b <;> simp [stop,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk
end
