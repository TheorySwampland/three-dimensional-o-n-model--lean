module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Observed

/-! Apply the test to the entire inverse row before evaluating the forward field or the measured field. The same signed measure occurs in both scalar readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Joining.Precision.Circuit.Roster (Words)
open Joining.Precision.Chart (valuation)
open scoped Classical

variable {κ B W : Type} [Fintype B] [MeasurableSpace W] {F : Frame κ}
    {u r H δ : ℝ} {m n : ℕ} {V : Finset Site}
    (C : Course F B m n u r H δ)
    {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ) (G : ∀ i, B → E i)
    (a : Words B V → N W) (f : Words B V → ℝ)
    {P Q : Table.Map W}
    (hP : ∀ x, O (fun i => G i (x i)) = N.eval _ (a x) P)
    (hQ : ∀ x, C.numerator V x = N.eval _ (a x) Q)

def joint := ∑ x, f x • a x

theorem joint_eval (P : Table.Map W) :
    N.eval _ (joint a f) P = ∑ x, N.eval _ (a x) P * f x := by
  rw [joint,map_sum,_root_.sum_apply]
  exact sum_congr rfl fun x _ => by rw [map_smul,_root_.smul_apply,smul_eq_mul,mul_comm]

include hP in
theorem joint_chart : valuation O G f = N.eval _ (joint a f) P := by
  rw [joint_eval,valuation]
  exact sum_congr rfl fun x _ => by rw [hP x]

include hQ in
theorem joint_board : C.source V f = N.eval _ (joint a f) Q := by
  rw [joint_eval,C.source_eq]
  exact sum_congr rfl fun x _ => by rw [hQ x]

include hP hQ in
theorem joint_error (α : ℝ) :
    valuation O G f - α * C.source V f =
      N.eval _ (joint a f) (P - α • Q) := by
  rw [joint_chart O G a f hP,joint_board C a f hQ,map_sub,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
