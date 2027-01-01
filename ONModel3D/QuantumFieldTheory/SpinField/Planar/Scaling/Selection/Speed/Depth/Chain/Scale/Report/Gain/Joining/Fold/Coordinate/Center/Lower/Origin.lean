module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Lower.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Coefficient

/-! Bring the fixed physical potential back to the original curtain while reading any lower degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet Reference
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Actual.Update (Layers)
open Word.Survey (innerSheet)
open Shift.Energy (Budget)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A} {hq : ∀ S y, 0 < entries q S y}
    {U : Reference.Expansion ℕ A X} {s N M k j r : ℕ} {x : X} {H : ℕ → Layers A}
    {d D c B L δ : ℝ}

theorem restrict_budget (hb : Budget q H k r d D) (hj : j ≤ k) :
    Budget q H j r d D := by
  have ht : Shift.order j r ≤ Shift.order k r :=
    Nat.mul_le_mul (Nat.succ_le_succ hj) (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))
  exact ⟨hb.homogeneous,hb.rate,hb.positive,
    fun i hi => (hb.layers i (hi.trans_le hj)).mono ht le_rfl le_rfl⟩

set_option maxHeartbeats 800000 in
theorem origin (hb : Budget q H k r d D) (hs : Shift.Screen q hq c B)
    (hc : 0 < c) (hB : 0 ≤ B) (hn : 32 ≤ N) (hm : 32*N ≤ M)
    (hr : 0 < r) (hU : Lattice.Compatible U)
    (hl : BoundedJet (table q hq (box M)) k 2 L (relative q U s x (box M)))
    (hC : Shift.Centered q hq U s k x M H r δ) (hj : j ≤ k)
    {f : Word A (2*N) → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    let P := table q hq (box (4*N))
    |coeff j (Ancestor.reading P (relative q U s x (box (4*N)))
      (centeredTest P (curtain N) (Marginal.weight H (4*N))
        (fun y => C (f (innerSheet N y)))))| ≤ Shift.amount j N M d D c B L δ := by
  have he := Shift.settle (restrict_budget hb hj) hs hc hB hn hm (v := 0) (by simp)
    hr hU (Decay.lower hl hj (by decide : 0 < 2) le_rfl) (descend hC hj) hf
  rw [at_origin] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
