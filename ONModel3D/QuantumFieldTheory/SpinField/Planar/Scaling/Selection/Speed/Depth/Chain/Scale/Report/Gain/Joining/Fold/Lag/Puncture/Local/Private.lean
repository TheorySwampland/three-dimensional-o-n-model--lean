module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Kernel

/-! Factor a product of selected private readings on their common input. A changed leg keeps exactly the original private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type}
    [∀ i, Fintype (Y i)] (T : ∀ i, Kernel Ω (Y i)) (f : ∀ i, Y i → Direction)

theorem subset_report (E : Finset ι) :
    report (Kernel.independent T) (fun o => ∏ i ∈ E, f i (o i)) =
      ∏ i ∈ E, report (T i) (f i) := by
  let g := fun i => if i ∈ E then f i else 1
  have ht (i : ι) : report (T i) (g i) = if i ∈ E then report (T i) (f i) else 1 := by
    by_cases h : i ∈ E
    · simp only [g,ite_eq_left h]
    simp only [g,ite_eq_right h,Condition.report_one]
  have hg (o : ∀ i, Y i) : (∏ i, g i (o i)) = ∏ i ∈ E, f i (o i) := by
    rw [show E = univ.filter (fun i => i ∈ E) by simp,prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ E <;> simp [g,hi]
  have hr := report_independent T g
  simp only [ht,hg,← prod_filter] at hr
  simpa using hr.symm

theorem change_report (i : ι) (v : Y i → Direction) :
    report (Kernel.independent T)
      (fun o => v (o i) * ∏ t ∈ univ.erase i, f t (o t)) =
    (∏ t ∈ univ.erase i, report (T t) (f t)) * report (T i) v := by
  let g := Function.update f i v
  have hi : g i = v := Function.update_self ..
  have ht (t : ι) (h : t ∈ univ.erase i) : g t = f t :=
    Function.update_of_ne (mem_erase.mp h).1 _ _
  have he (o : ∀ i, Y i) :
      (∏ t, g t (o t)) = v (o i) * ∏ t ∈ univ.erase i, f t (o t) := by
    rw [← mul_prod_erase _ (fun t => g t (o t)) (mem_univ i),hi]
    exact congrArg (v (o i) * ·) (prod_congr rfl fun t h => congrFun (ht t h) _)
  have hh := report_independent T g
  simp only [he] at hh
  rw [← hh,← mul_prod_erase _ (fun t => report (T t) (g t)) (mem_univ i),hi,mul_comm]
  exact congrArg (· * report (T i) v) (prod_congr rfl fun t h =>
    congrArg (report (T t)) (ht t h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
