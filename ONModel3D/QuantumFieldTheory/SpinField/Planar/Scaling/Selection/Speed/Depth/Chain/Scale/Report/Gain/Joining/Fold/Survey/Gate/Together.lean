module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Cross

/-! Apply all crossings to one trial. The upper bounds needed for the alarm and its coarse prediction are ordinary subproduct bounds, without any nested changes of law. -/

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

variable {E : I → Evidence W} {P B H : I → (Pattern 2 Λ × W) → ℝ} {level : I → ℕ}
    [IsProbabilityMeasure w.law]

variable {G : I → Evidence W}

theorem together (hr : ∀ i, Route w (E i) (G i) (P i) (B i) δ)
    (hk : 0 < κ) (hd : 0 < δ) (hu : δ ≤ 1) (hF : ∀ i, Floor w (G i) κ)
    (hv : ∀ i, (∫ x, P i x ∂w.law) ≤ κ * δ)
    (he : ∀ i j, i ≠ j → level j ≤ level i →
      Recorded (E i) (P j) ∧ Recorded (E i) (B j) ∧ (G j).Adds (E i))
    (ha : 0 < α) (hb : 0 < β) (hε : 0 ≤ ε) (hh : 2*δ + ε ≤ β^4)
    (h₁ : Moment w.law B (α^2))
    (h₂ : Moment w.law (fun i => predicted w (G i) (B i)) ε) :
    Moment w.law P (α+β) := by
  have hy i : Bounded (predicted w (G i) (B i)) :=
    (hr i).bounded.average _
  have hH i := bounded_bill hd.le (hy i)
  have hu' (i) := predicted_recorded w (G i) (B i) δ
  have hx := bill_moment hd.le hy h₂
  refine probability (E := E) (level := level) (fun i => (hr i).test) (fun i => (hr i).bounded)
    hH hd (fun i => bill_floor hd.le hu (hy i))
    (fun i => (hu' i).mono (hr i).retained) ?_
    (fun i => (hr i).short hk (hF i) (hv i)) ha hb h₁ (hx.mono ?_ hh)
  · intro i j hij hj
    obtain ⟨h₁,h₂,h₃⟩ := he i j hij hj
    exact ⟨h₁,h₂,(hu' j).mono h₃⟩
  exact add_nonneg (mul_nonneg zero_le_two hd.le) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
