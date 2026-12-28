module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # The three-halves moment on a product of two copies of the full state -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

def Moment (μ : Measure Ω) (K : Ω × Ω → ℝ) (C : ℝ) : Prop :=
  Integrable (fun q => K q ^ (3/2 : ℝ)) (μ.prod μ) ∧
    (∫ q, K q ^ (3/2 : ℝ) ∂μ.prod μ) ≤ C

theorem Moment.congr (h : Moment μ D C) (he : D =ᵐ[μ.prod μ] K) : Moment μ K C := by
  have he' : (fun q => D q ^ (3/2 : ℝ)) =ᵐ[μ.prod μ] (fun q => K q ^ (3/2 : ℝ)) :=
    he.mono fun _ h => congrArg (· ^ (3/2 : ℝ)) h
  exact ⟨h.1.congr he',(integral_congr_ae he'.symm).trans_le h.2⟩

theorem Moment.project (h : Moment μ D C) (hd : ∀ q, 0 ≤ D q) (hk : ∀ q, 0 ≤ K q)
    {s : MeasurableSpace (Ω × Ω)} (he : K =ᵐ[μ.prod μ] (μ.prod μ)[D | s]) : Moment μ K C := by
  have hl : Integrable (fun q => ‖D q‖ ^ (3/2 : ℝ)) (μ.prod μ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hd _)] using h.1
  have hp : 1 ≤ (3/2:ℝ) := by norm_num
  have hi := Integrable.norm_condExp_rpow_le (m := s) hp hl
  have hq := integral_norm_condExp_rpow_le (m := s) hp hl
  have eq : (fun q => K q ^ (3/2 : ℝ)) =ᵐ[μ.prod μ]
      (fun q => ‖((μ.prod μ)[D | s]) q‖ ^ (3/2 : ℝ)) := by
    filter_upwards [he] with q hq'
    rw [← hq',Real.norm_eq_abs,abs_of_nonneg (hk q)]
  refine ⟨?_,(integral_congr_ae eq).trans_le (hq.trans ?_)⟩
  · refine (Integrable.mono' (integrable_condExp (m := s)
      (f := fun q => ‖D q‖ ^ (3/2:ℝ))) ?_ ?_).congr eq.symm
    · exact ((integrable_condExp (μ := μ.prod μ) (m := s) (f := D)).1.norm.aemeasurable.pow_const _).aestronglyMeasurable
    filter_upwards [hi] with q hq'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hq'
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hd _)] using h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
