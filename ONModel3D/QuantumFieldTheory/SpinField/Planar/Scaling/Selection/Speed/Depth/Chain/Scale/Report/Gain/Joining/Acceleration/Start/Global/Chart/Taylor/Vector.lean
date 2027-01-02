module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Column

/-! Sample the terminal atom as a bounded linear map in the velocity before the direction is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor

open Network Network.Flow
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Transfer (Values Vector)
open Transfer.RealArc (column matrix sampled lift atoms dual)
open Letter.Period.Magnetic (N)
open scoped Classical Topology
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {o : F.Tables} {g : G.Tables}
    {d : ℕ} {η : Wide} {C c : ℝ} {W : Values}
    (s : F.Solvable ι T d o W)
set_option maxHeartbeats 1000000

def columnMap (he : G.ends = F.ends) (η : Wide) (X : Table.Map F.Tone) :
    (Fin d → ℝ) →L[ℝ] Vector G :=
  ∑ j, StrongDual.smulRightL ℝ (Fin d → ℝ) (Vector G) (ContinuousLinearMap.proj j)
    (fun i => (atoms s).sampled η (F.put o η.width X) (lift he i,j))

theorem columnMap_analytic (he : G.ends = F.ends) (η : Wide) :
    AnalyticAt ℝ (columnMap s he η) (F.slice o η.width) := by
  have ha := ((atoms s).analytic_sampled η).comp_of_eq
    (Slot.put_analytic o η _) (F.put_slice o η.width)
  unfold columnMap
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  refine ((StrongDual.smulRightL ℝ (Fin d → ℝ) (Vector G)
    (ContinuousLinearMap.proj j)).analyticAt _).comp ?_
  exact analyticAt_pi_iff.mpr fun i =>
    ((Table.eval (lift he i,j)).analyticAt _).comp ha

variable {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
    (v : ℝ → Fin d → ℝ)

theorem columnMap_value : (fun t => columnMap s e.ends η (x t) (v t)) = column e s v := by
  funext t i
  rw [columnMap,_root_.sum_apply,Finset.sum_apply]
  rfl

theorem column_price (he : G.ends = F.ends) (η : Wide) (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ (x : ℝ → Table.Map F.Tone) (y : ℝ → Table.Map G.Tone)
      (e : Start.Local.Repricing F G c η o g x y)
      (v : ℝ → Fin d → ℝ), AnalyticAt ℝ v 0 → Priced C x → Priced C v →
        Priced B (column e s v) := by
  obtain ⟨B,hB,h⟩ := variable_price (columnMap_analytic s he η) hC
  refine ⟨B,hB,fun x y e v hv hx hp => ?_⟩
  rw [← columnMap_value]
  exact h x v e.first hv e.left hx hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor
end
