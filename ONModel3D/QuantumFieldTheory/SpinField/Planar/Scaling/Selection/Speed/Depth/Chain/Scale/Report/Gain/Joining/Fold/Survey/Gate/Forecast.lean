module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Together

/-! The posterior alarm frequency factors through the reported word at all samples. Extend by zero on words with no representing sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded Reads alarm bounded_alarm)
open Sweep (Census Rate Runs kept kept_bounded)
open Precision.Forest (value)
open Precision.Portion (UnitTest ratio excess Moment Inward)
open scoped Classical ProbabilityTheory

variable {W I : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {w : Weight Λ W}

variable {D F : Evidence W} {X Y Z : (Pattern 2 Λ × W) → ℝ} {ε κ η δ α β : ℝ}

omit [Fintype W] [MeasurableSingletonClass W] in
theorem factor_record {A : Type} {f : W → A} (hx : Bounded X)
    (hr : Recorded (Evidence.record f) X) :
    ∃ g : A → ℝ, (∀ y, g y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ x, X x = g (f x.2) := by
  let g (y : A) :=
    if h : ∃ x : Pattern 2 Λ × W, f x.2 = y then X h.choose else 0
  refine ⟨g,?_,?_⟩
  · intro y
    unfold g
    split
    · exact ⟨hx.lower _,hx.upper _⟩
    exact ⟨le_rfl,zero_le_one⟩
  intro x
  have h : ∃ y : Pattern 2 Λ × W, f y.2 = f x.2 := ⟨x,rfl⟩
  rw [show g (f x.2) = X h.choose from dite_eq_left h]
  exact hr _ _ ⟨fun _ hi => (notMem_empty _ hi).elim,h.choose_spec⟩

theorem forecast {A : Type} (w : Weight Λ W) [IsProbabilityMeasure w.law] (f : W → A) (hx : Bounded X) :
    ∃ g : A → ℝ, (∀ y, g y ∈ Set.Icc (0:ℝ) 1) ∧
      (∫ x, g (f x.2) ∂w.law) = (∫ x, X x ∂w.law) ∧
      ∀ x, predicted w (Evidence.record f) X x = g (f x.2) := by
  obtain ⟨g,hg,he⟩ := factor_record (hx.average _) (average_recorded w (Evidence.record f) X)
  refine ⟨g,hg,?_,he⟩
  refine (integral_congr_ae (.of_forall fun x => (he x).symm)).trans ?_
  exact hx.invariant _ (w.stationary _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
