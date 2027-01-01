module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Weight

/-! Extract the vacuum from an unmarked physical pressure at the actual parameter. Its size may depend on the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset
open scoped Classical

variable {U : Finset Site} {t α D P : ℂ} {z : ℝ}
    {u u₀ g g₀ f f₀ : Finset Site → ℂ}

def byVacuum (α : ℂ) (f : Finset Site → ℂ) : Finset Site → ℂ :=
  fun X => f X / α

def Factored (U : Finset Site) (t α : ℂ) (u g : Finset Site → ℂ) : Prop :=
  ∀ X ⊆ U, t^X.card * u X = α * (t^X.card * g X)

theorem Factored.nonzero (h : Factored U t α u g) (he : D = evaluate t u U) (hd : D ≠ 0) :
    α ≠ 0 :=
  left_ne_zero_of_mul ((he.trans (lifted h)).symm.trans_ne hd)

theorem Factored.byVacuum (ha : α ≠ 0) (f : Finset Site → ℂ) :
    Factored U t α f (Normalize.byVacuum α f) := by
  intro X _
  rw [Normalize.byVacuum,mul_left_comm α,mul_div_cancel₀ _ ha]

theorem Factored.ratio (h : Factored U t α u g) (he : D = evaluate t u U)
    (ha : α ≠ 0) (hf : P = evaluate t f U) :
    P / D = evaluate t (Normalize.byVacuum α f) U / evaluate t g U := by
  rw [he,hf,lifted h,lifted (Factored.byVacuum ha f),mul_div_mul_left _ _ ha]

theorem comparison (h : Factored U t α u g) (h₀ : Factored U t α u₀ g₀)
    (he : D = evaluate t u U) (he₀ : evaluate t u₀ U = 1)
    (hf : P = evaluate t f U) (hf₀ : (z:ℂ) = evaluate t f₀ U) (hc : f ∅ = f₀ ∅) :
    α ≠ 0 ∧
    (P / D).re = (evaluate t (byVacuum α f) U / evaluate t g U).re ∧
    z = (evaluate t (byVacuum α f₀) U / evaluate t g₀ U).re ∧
    byVacuum α f ∅ = byVacuum α f₀ ∅ := by
  have ha := h₀.nonzero he₀.symm one_ne_zero
  refine ⟨ha,congrArg Complex.re (h.ratio he ha hf),?_,congrArg (· / α) hc⟩
  rw [← h₀.ratio he₀.symm ha hf₀,div_one,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
