module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Value

/-! For a fixed assignment on the tested sites, separate the price of the assignment from the prices that remain to be inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}

def pin (M : Finset Site) (p : ↥M → A) (x : ↥T.zone → A) :=
  if forgetWord T M x = p then entries T.base T.zone x else 0

def touch (M : Finset Site) (p : ↥M → A) (t : ℂ) :=
  ∏ i : ↥M, (1 + T.u i.val (p i) t)

theorem split_sheet (hM : M ⊆ T.zone) (x : ↥T.zone → A) (t : ℂ) :
    sheet T t T.zone x = touch T M (forgetWord T M x) t * sheet T t (T.zone \ M) x := by
  rw [sheet,sheet,Finset.prod_apply,Finset.prod_apply,← prod_sdiff hM,mul_comm]
  refine congrArg (· * _) ?_
  rw [← prod_attach M]
  refine prod_congr rfl fun i _ => ?_
  have hi := hM i.property
  change 1 + Vacuum.initial T t i.val x = 1 + T.u i.val (Translation.complete T.zone x i.val) t
  simp only [Vacuum.initial,Translation.complete,dite_eq_left hi]

omit [Nonempty A] in
theorem touch_analytic (hd : T.Disk δ K) {z : ℂ} (hz : z ∈ ball (0:ℂ) δ) (p : ↥M → A) :
    AnalyticAt ℂ (touch T M p) z :=
  Finset.analyticAt_fun_prod _ fun _ _ =>
    analyticAt_const.add ((hd.smooth _ _).analyticOnNhd isOpen_ball _ hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
