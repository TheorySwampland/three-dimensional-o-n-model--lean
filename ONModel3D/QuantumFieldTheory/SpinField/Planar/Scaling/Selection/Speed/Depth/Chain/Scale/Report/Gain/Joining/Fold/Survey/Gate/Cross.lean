module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Bill

/-! A trial may use its own census and local grid for each location. Its two posteriors come from a single weight. -/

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

structure Route (w : Weight Λ W) (D F : Evidence W) (X Y : Pattern 2 Λ × W → ℝ)
    (δ : ℝ) : Prop where
  retained : F.Adds D
  bounded : Bounded Y
  test : Bounded X
  paid : ∀ x, (∫ y, kept X Y y ∂w.posterior D x) ≤
    δ + (∫ y, X y ∂w.posterior F x) + ∫ y, Y y ∂w.posterior F x

theorem route {T A : Type} [Fintype T] {d θ ρ q : ℝ} {K : ℕ}
    {ok : Finset T → Prop} {a : Pattern 2 Λ × W → A} {J : T → Pattern 2 Λ × W → ℝ}
    (c : Census K d ρ ε ok) (hr : Rate K θ d ρ q) (hj : ∀ i, Bounded (J i))
    (ht : ε ≤ δ) (hd : F.Adds D) (hf : Bounded X) (ha : Reads a X)
    (hs : ∀ x, Runs c.fail J a θ (w.posterior D x) (w.posterior F x)) :
    Route w D F X (alarm c.lists J) δ := by
  refine ⟨hd,bounded_alarm hj _,hf,fun x => ?_⟩
  exact (c.kept_estimate hr hj (hs x) hf ha).trans
    (add_le_add (add_le_add ht le_rfl) le_rfl)

def predicted (w : Weight Λ W) (F : Evidence W) (Y : Pattern 2 Λ × W → ℝ)
    (x : Pattern 2 Λ × W) := ∫ y, Y y ∂w.posterior F x

theorem predicted_recorded (w : Weight Λ W) (F : Evidence W) (Y : Pattern 2 Λ × W → ℝ)
    (δ : ℝ) : Recorded F (bill δ (predicted w F Y)) := by
  intro x y he
  rw [bill,bill,predicted,predicted,w.same _ he]

variable [IsProbabilityMeasure w.law]

theorem Route.short (h : Route w D F X Y δ)
    (hk : 0 < κ) (hF : Floor w F κ) (ht : (∫ y, X y ∂w.law) ≤ κ*δ) (x : Pattern 2 Λ × W) :
    (∫ y, kept X Y y ∂w.posterior D x) ≤ bill δ (predicted w F Y) x := by
  refine le_min ((kept_bounded h.test h.bounded).average (w.posterior D) |>.upper x) ?_
  have hi := atom hF hk h.test ht x
  exact (h.paid x).trans (add_le_add ((add_le_add le_rfl hi).trans_eq (two_mul δ).symm) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
