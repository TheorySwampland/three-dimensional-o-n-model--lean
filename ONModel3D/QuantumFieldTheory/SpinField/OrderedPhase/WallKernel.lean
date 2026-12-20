module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Separation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! Reflection positivity with bonds across a mirror. With the fixed spins
held constant, all crossing terms enter the exponential Gram kernel on the
two copies of the open half. The feature family may be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {N : ℕ+} {T : Type} [Fintype T] {I : Type*} [Fintype I]

/-- Condition on the fixed spins and use independent variables for the two open halves. -/
theorem integral_nonneg_of_stitch (m : Critical.Mirror T) {F : (T → Spin N) → ℝ}
    (hc : Continuous F)
    (h : ∀ σ, 0 ≤ ∫ η, ∫ ζ, F (m.stitch σ η ζ)
      ∂spinProduct N ↥m.side ∂spinProduct N ↥m.side) :
    0 ≤ ∫ ω, F ω ∂spinProduct N T := by
  apply Critical.integral_nonneg_of_overwrite m.embedding
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  intro σ
  have hi : Integrable (F ∘ overwrite m.embedding σ)
      (spinProduct N (↥m.side ⊕ ↥m.side)) :=
    (hc.comp (m.continuous_overwrite σ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (η ζ : ↥m.side → Spin N) :
      joinSpins N (Equiv.refl _) (η,ζ) = Sum.elim η ζ := by
    funext x
    cases x with
    | inl i => exact joinSpins_left (Equiv.refl _) η ζ i
    | inr i => exact joinSpins_right (Equiv.refl _) η ζ i
  have hm := joinSpins_preserving N (Equiv.refl (↥m.side ⊕ ↥m.side))
  rw [← hm.integral_comp' (fun η => F (overwrite m.embedding σ η))]
  refine le_of_le_of_eq ?_ (integral_prod _ (hm.integrable_comp_of_integrable hi)).symm
  simpa only [Function.comp_apply,hj,Critical.Mirror.stitch] using h σ

theorem integral_nonneg (m : Critical.Mirror T) {β : ℝ} (hβ : 0 ≤ β)
    {H A : (T → Spin N) → ℝ} (hH : m.Splits H) (hcH : Continuous H)
    (hA : m.ReadsHalf A) (hcA : Continuous A) (X : I → C((T → Spin N),ℝ))
    (hX : ∀ i, m.ReadsHalf (X i)) :
    0 ≤ ∫ ω, A (ω ∘ m.flip) * A ω *
      Real.exp (β * (H ω + ∑ i, X i ω * X i (ω ∘ m.flip))) ∂spinProduct N T := by
  have hr : Continuous fun ω : T → Spin N => ω ∘ m.flip :=
    continuous_pi fun x => continuous_apply (m.flip x)
  have hs : Continuous fun ω => ∑ i, X i ω * X i (ω ∘ m.flip) :=
    continuous_finsetSum _ fun i _ => (X i).continuous.mul ((X i).continuous.comp hr)
  apply integral_nonneg_of_stitch m
    (((hcA.comp hr).mul hcA).mul (continuous_const.mul (hcH.add hs)).rexp)
  intro σ
  let d : C((↥m.side → Spin N),T → Spin N) := ⟨fun η => m.stitch σ η η,by
    apply (m.continuous_overwrite σ).comp (f := fun η => Sum.elim η η)
    apply continuous_pi
    rintro (i|i) <;> exact continuous_apply i⟩
  let a (i : I) := (X i).comp d
  let f : C((↥m.side → Spin N),ℝ) := ⟨m.halfReading β H A σ,
    (hcA.comp d.continuous).mul
      ((continuous_const.mul (hcH.comp d.continuous)).div_const _).rexp⟩
  refine (ReflectionKernel.integral_nonneg (spinProduct N ↥m.side) hβ a f).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with η
  apply integral_congr_ae
  filter_upwards with ζ
  dsimp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  rw [mul_add β,Real.exp_add,← mul_assoc,m.factor β hH hA hA]
  have he (i : I) : X i (m.stitch σ η ζ) * X i (m.stitch σ η ζ ∘ m.flip) =
      a i η * a i ζ := by
    rw [m.stitch_flip]
    exact congrArg₂ (· * ·) (hX i _ _ fun _ hx => m.stitch_left σ η ζ η hx)
      (hX i _ _ fun _ hx => m.stitch_left σ ζ η ζ hx)
  simp only [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wall
end
