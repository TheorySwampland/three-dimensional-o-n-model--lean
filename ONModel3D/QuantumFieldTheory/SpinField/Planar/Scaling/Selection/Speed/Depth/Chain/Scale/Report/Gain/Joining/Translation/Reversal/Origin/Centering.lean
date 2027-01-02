module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Discrepancy

/-! Center the test on its actual board quotient. The common scalar disappears before the error is estimated, with no lower bound on an auxiliary vacuum. -/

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

def centered :=
  joint a f - (C.source V f / C.source V (fun _ => 1)) • joint a (fun _ => 1)

include hQ in
theorem centered_board (hn : C.source V (fun _ => 1) ≠ 0) :
    N.eval _ (centered C a f) Q = 0 := by
  rw [centered,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
    ← joint_board C a f hQ,← joint_board C a _ hQ,div_mul_cancel₀ _ hn,sub_self]

include hP hQ in
theorem centered_measurement (hn : C.source V (fun _ => 1) ≠ 0) (α : ℝ) :
    N.eval _ (centered C a f) (P - α • Q) = valuation O G f -
      C.source V f / C.source V (fun _ => 1) * valuation O G (fun _ => 1) := by
  rw [map_sub,map_smul,smul_eq_mul,centered_board C a f hQ hn,mul_zero,sub_zero]
  rw [centered,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
    ← joint_chart O G a f hP,← joint_chart O G a _ hP]

include hP hQ in
theorem centered_error (hp : 0 < valuation O G (fun _ => 1))
    (hn : C.source V (fun _ => 1) ≠ 0) (α : ℝ) :
    valuation O G f / valuation O G (fun _ => 1) - C.source V f / C.source V (fun _ => 1) =
      N.eval _ (centered C a f) (P - α • Q) / valuation O G (fun _ => 1) := by
  rw [centered_measurement C O G a f hP hQ hn α,sub_div,mul_div_cancel_right₀ _ hp.ne']

include hP hQ in
theorem joint_discrepancy (hp : 0 < valuation O G (fun _ => 1))
    (hn : C.source V (fun _ => 1) ≠ 0) {d₀ d₁ B₀ α : ℝ}
    (h : |N.eval _ (joint a f) (P - α • Q)| ≤ d₁)
    (h₀ : |N.eval _ (joint a (fun _ => 1)) (P - α • Q)| ≤ d₀)
    (hb : |C.source V f / C.source V (fun _ => 1)| ≤ B₀) :
    |valuation O G f / valuation O G (fun _ => 1) -
      C.source V f / C.source V (fun _ => 1)| ≤
        (d₁ + d₀*B₀) / valuation O G (fun _ => 1) := by
  rw [← joint_error C O G a f hP hQ α] at h
  rw [← joint_error C O G a _ hP hQ α] at h₀
  exact C.discrepancy O G hp hn f h h₀ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
