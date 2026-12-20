module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WordControl

/-! Order-zero control on a fixed compact set. The majorant depends on
the compact set and the word length, not on derivatives of the test or
on the component labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation Set

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

theorem decay_pos (x : Point 2) : 0 < decay x := by
  unfold decay
  positivity

theorem continuous_decay : Continuous decay := by
  unfold decay
  apply Continuous.inv₀
  · fun_prop
  · intro x
    positivity

theorem JointConvergence.compact_control (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    {K : Set (Config 2 n)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin n → Fin N) (f : Test 2 n) (D : ℝ), 0 ≤ D →
      (∀ x, f x ≠ 0 → x ∈ K) → (∀ x, ‖f x‖ ≤ D) → ‖M n l f‖ ≤ C * D := by
  let w (x : Config 2 n) := ∏ i, decay (x i)
  have hw (x) : 0 < w x := Finset.prod_pos fun i _ => decay_pos _
  have hc : Continuous w := continuous_finsetProd _ fun i _ =>
    continuous_decay.comp (continuous_apply i)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (hc.inv₀ fun x => (hw x).ne').continuousOn
  have hg := growthConstant_pos
  refine ⟨growthConstant * (n.factorial : ℝ)^2 * |B|,by positivity,?_⟩
  intro l f D hD hs hf
  rw [mul_assoc _ |B|]
  refine h.decay_bound ht hp he l f (by positivity) ?_
  intro x
  by_cases hx : f x = 0
  · rw [hx,norm_zero]
    exact mul_nonneg (by positivity) (hw x).le
  have hle : (w x)⁻¹ ≤ |B| :=
    (le_trans (le_abs_self _) (by simpa only [Pi.inv_apply,Real.norm_eq_abs] using hB x (hs x hx))).trans
      (le_abs_self _)
  have h1 := (inv_le_iff_one_le_mul₀ (hw x)).mp hle
  exact (hf x).trans ((le_mul_of_one_le_right hD h1).trans_eq (by unfold w; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
