module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Moment.Exchange

/-! # Sign moments on the independent spin copies

Compactness gives a uniform bound on the signed factor. Measurability
uses the coordinate projections of the sign sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Finset Magnetic

theorem sign_continuous (A : Finset Tag) : Continuous (Function.uncurry (Signs.product A)) := by
  refine continuous_finsetProd A fun j _ => ?_
  have hc (i) : Continuous fun q : Signs.Draw × Channel.Field => Relay.answer (q.1 j) i :=
    (continuous_of_discreteTopology (f := fun y => Relay.answer y i)).comp
      ((continuous_apply j).comp continuous_fst)
  exact continuous_const.add (((hc 0).mul ((Signs.continuous_leg j 0).comp continuous_snd)).add
    ((hc 1).mul ((Signs.continuous_leg j 1).comp continuous_snd)))

theorem sign_bound (A : Finset Tag) {f : Channel.Field → ℝ} (hf : Continuous f) (k : ℕ) :
    ∃ C : ℝ, ∀ ω : Fin k → Channel.Field, ∀ y : Signs.Draw,
      ‖∏ i, f (ω i) * Signs.product A y (ω i)‖ ≤ C := by
  have hc : Continuous (fun p : (Fin k → Channel.Field) × Signs.Draw =>
      ∏ i, f (p.1 i) * Signs.product A p.2 (p.1 i)) := by
    refine continuous_finsetProd _ fun i _ => ?_
    have hi : Continuous (fun p : (Fin k → Channel.Field) × Signs.Draw => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact (hf.comp hi).mul ((sign_continuous A).comp (continuous_snd.prodMk hi))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun ω y => hC (ω,y) (Set.mem_univ _)⟩

private theorem sign_entry {E : Type} [MeasurableSpace E]
    (T : Signs.Draw → Channel.Field → ℝ) (hT : Measurable (Function.uncurry T))
    {f : Channel.Field → ℝ} (hf : Continuous f)
    {ω : E → Channel.Field} {y : E → Signs.Draw} (hω : Measurable ω) (hy : Measurable y) :
    Measurable fun p => f (ω p) * T (y p) (ω p) :=
  (hf.measurable.comp hω).mul (hT.comp (hy.prodMk hω))

theorem sign_measurable (A : Finset Tag) {f : Channel.Field → ℝ} (hf : Continuous f) (k : ℕ) :
    Measurable (fun p : (Fin k → Channel.Field) × Signs.Draw =>
      ∏ i, f (p.1 i) * Signs.product A p.2 (p.1 i)) := by
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have hi : Measurable (fun p : (Fin k → Channel.Field) × Signs.Draw => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact sign_entry _ (Signs.measurable_product A) hf hi measurable_snd

theorem sign_moment (μ : Channel.State) (A : Finset Tag)
    {f : Channel.Field → ℝ} (hf : Continuous f) (k : ℕ) :
    Integrable (fun y => (∫ σ, f σ * Signs.product A y σ ∂μ.toMeasure)^k) bits ∧
      (∫ y, (∫ σ, f σ * Signs.product A y σ ∂μ.toMeasure)^k ∂bits) =
        ∫ ω : Fin k → Channel.Field, (∏ i, f (ω i)) *
          (∫ y, ∏ i, Signs.product A y (ω i) ∂bits) ∂Measure.pi fun _ => μ.toMeasure := by
  obtain ⟨C,hC⟩ := sign_bound A hf k
  have hi := Integrable.of_bound (μ := (Measure.pi fun _ : Fin k => μ.toMeasure).prod bits)
    (sign_measurable A hf k).aestronglyMeasurable C (ae_of_all _ fun p => hC p.1 p.2)
  obtain ⟨h₁,h₂⟩ := power_exchange μ (fun y σ => f σ * Signs.product A y σ) k hi
  refine ⟨h₁,h₂.trans ?_⟩
  simp only [prod_mul_distrib, integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
