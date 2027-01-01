module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Explore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Excess

/-! The exact pins of a raw trial retain the earlier observations, even on null fibres. A single conditional upper bound therefore applies with any product of earlier ratios. -/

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

def Recorded (D : Evidence W) (X : (Pattern 2 Λ × W) → ℝ) : Prop :=
  ∀ x y, D.same x y → X x = X y

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Recorded.mono (h : Recorded D X) (hd : D.Adds F) : Recorded F X :=
  fun _ _ he => h _ _ (hd.same he)

theorem average_recorded (w : Weight Λ W) (F : Evidence W) (Y : (Pattern 2 Λ × W) → ℝ) :
    Recorded F (fun x => ∫ y, Y y ∂w.posterior F x) := by
  intro x y he
  dsimp only
  rw [w.same _ he]

variable [IsProbabilityMeasure w.law]

theorem observe (hi : Integrable X w.law) (hj : Integrable Z w.law)
    (hn : ∀ x, 0 ≤ X x) (he : ∀ x, (∫ y, X y ∂w.posterior D x) ≤ Z x) :
    value w.law X ≤ value w.law Z := by
  have hp := w.stationary D
  have hu : Integrable X (((w.posterior D) ∘ₖ (Kernel.const Unit w.law)) ()) := by
    simpa only [Kernel.comp_const,Kernel.const_apply,hp] using hi
  have hv := Kernel.integral_comp (a := ()) (κ := Kernel.const Unit w.law) (η := w.posterior D) hu
  simp only [Kernel.comp_const,Kernel.const_apply,hp] at hv
  unfold value
  rw [hv]
  exact integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg hn) hj (.of_forall he)

theorem turn (hZ : Recorded D Z) (hY : Recorded D Y) (h₀ : ∀ x, 0 ≤ X x)
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (hi : Integrable ((fun x => X x / Y x) * Z) w.law) (hj : Integrable Z w.law)
    (ht : ∀ x, (∫ y, X y ∂w.posterior D x) ≤ Y x) :
    value w.law ((fun x => X x / Y x) * Z) ≤ value w.law Z := by
  refine observe (D := D) hi hj (fun x => mul_nonneg (div_nonneg (h₀ x) (hy x).le) (hz x)) ?_
  intro x
  have he : ((fun y => X y / Y y) * Z) =ᵐ[w.posterior D x] fun y => X y / Y x * Z x :=
    (w.stay D x).mono fun y hr => by simp only [Pi.mul_apply,hY x y hr,hZ x y hr]
  rw [integral_congr_ae he,integral_mul_const,integral_div]
  exact mul_le_of_le_one_left (hz x) ((div_le_one (hy x)).mpr (ht x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
