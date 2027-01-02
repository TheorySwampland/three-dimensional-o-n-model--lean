module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Reading

/-! The index family used for joint calibration and the original ordered
list give exactly the same normalized magnetic product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter Finset Reference WordJet PowerSeries
open Meet (PositiveScale)
open Meet.Weight (actual)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Expense (Same)
open scoped Classical
open Lag.Puncture (source)
open Survey (Index)
open TreeJet (Baseline Consistent table)
open Meet.Reading (project)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {μ : Fin 2 → A → ℝ} {s j n k : ℕ} {u v : List Signal.Mark}
    {V : X → X → Word A (j^2) → Direction} {x y : X}

variable [Nonempty A] {T S : Finset Site}

theorem calibrated_word (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (w : Fin n → Signal.Mark) (hw : ∀ i, (w i).1 ∈ S) (h : S ⊆ T) (ht : box (j^2) ⊆ T)
    (μ : Fin 2 → A → ℝ) (V : X → X → Word A (j^2) → Direction) (x y : X) :
    let Q := table hb T x
    Q.law ((Shift.word μ U s j x w hw ∘ project h) * Relay.center Q (V x y ∘ project ht)) =
      Lag.insertMarked μ U s j (List.ofFn w) V x y := by
  intro Q
  let e : Index (List.ofFn w) ≃ Fin n := finCongr List.length_ofFn
  have hh (i : Index (List.ofFn w)) : (List.ofFn w).get i = w (e i) := List.get_ofFn w i
  have ha (i : Index (List.ofFn w)) : ((List.ofFn w).get i).1 ∈ T := by
    rw [hh]
    exact h (hw _)
  rw [← on_box hb hc ha ht]
  have hz : source μ U s j x (List.ofFn w) ha = Shift.word μ U s j x w hw ∘ project h := by
    funext z
    obtain ⟨a,rfl⟩ := Exchange.Lift.onto T z
    let f (p : Signal.Mark) := Shift.direct μ U s j x p (a p.1)
    change (∏ i, f ((List.ofFn w).get i)) = ∏ i, f (w i)
    exact Fintype.prod_equiv e _ _ fun i => congrArg f (hh i)
  rw [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
