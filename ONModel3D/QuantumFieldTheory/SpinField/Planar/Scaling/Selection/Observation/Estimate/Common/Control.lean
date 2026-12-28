module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Test

/-! Pointwise cost of an insertion after subtracting the same
translation-relative magnetic coefficient from every leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical MeasureTheory

variable {a : Spacing} {n : ℕ}

def Control (P : Partition a) (W : Window n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (U : Raw) (l : Fin n → Fin 2) (X : Finset (Fin n → Site)) (G : (Fin n → Site) → ℝ)
    (t₀ t κ τ L C E : ℝ) : Prop :=
  ∀ x ∈ X, ∀ j k, k ∈ P.levels → ∀ z ∈ (P.shell k).offsets,
    ∃ s ≥ t₀, |s - t| ≤ k * τ + L ∧
      |(P.shell k).r ^ 3 * (P.shell k).length * (W.mask x j k z *
          moment ν l x (observable a U (P.channel k)) (P.anchor k (x j) + z)) -
        (P.shell k).b z * spinMoment ν l x| ≤
        C * G x * ((price U s + E) * Real.exp (-κ * (k * τ)))

theorem Control.mono {P : Partition a} {W : Window n} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Raw} {l : Fin n → Fin 2} {X : Finset (Fin n → Site)} {G : (Fin n → Site) → ℝ}
    {t₀ t κ τ L C E L' C' E' : ℝ} (h : Control P W ν U l X G t₀ t κ τ L C E)
    (hG : ∀ x ∈ X, 0 ≤ G x) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hL' : L ≤ L') (hC' : C ≤ C') (hE' : E ≤ E') :
    Control P W ν U l X G t₀ t κ τ L' C' E' := by
  intro x hx j k hk z hz
  obtain ⟨s,hs,hst,hb⟩ := h x hx j k hk z hz
  refine ⟨s,hs,hst.trans (add_le_add le_rfl hL'),hb.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC' (hG x hx))
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hE') (Real.exp_pos _).le)
    (mul_nonneg (add_nonneg (price_nonneg _ _) hE) (Real.exp_pos _).le)
    (mul_nonneg (hC.trans hC') (hG x hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
