module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Sample

/-! A price for the strong analytic input controls every normalized disconnected word, while the original strong chart controls the dual matrix read before repricing. -/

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

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem free_price (g : G.Tables) (η : Wide) (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ y : ℝ → Table.Map G.Tone, AnalyticAt ℝ y 0 →
      y 0 = G.slice g η.width → Priced C y →
        Priced B (Transfer.RealArc.sample G g η y) := by
  let U := fun X : Table.Map G.Tone => N.pre (Prod.mk η) measurable_prodMk_left
    ((G.read g id measurable_id).map (G.put g η.width X))
  have hu : AnalyticAt ℝ U (G.slice g η.width) :=
    ((N.pre (Prod.mk η) measurable_prodMk_left).analyticAt _).comp
      ((G.read g id measurable_id).analytic.comp_of_eq
        (Slot.put_analytic g η _) (by rw [G.put_slice]))
  exact composition hu hC

def dualMap (he : G.ends = F.ends) (η : Wide) (X : Table.Map F.Tone) :
    Transfer.Dual G :=
  fun i => (dual s).sampled η (F.put o η.width X) (lift he i.1,lift he i.2)

theorem dualMap_analytic (he : G.ends = F.ends) (η : Wide) :
    AnalyticAt ℝ (dualMap s he η) (F.slice o η.width) := by
  have ha := ((dual s).analytic_sampled η).comp_of_eq
    (Slot.put_analytic o η _) (F.put_slice o η.width)
  exact analyticAt_pi_iff.mpr fun i =>
    ((Table.eval (lift he i.1,lift he i.2)).analyticAt _).comp ha

theorem dual_price (he : G.ends = F.ends) (η : Wide) (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ (x : ℝ → Table.Map F.Tone) (y : ℝ → Table.Map G.Tone)
      (e : Start.Local.Repricing F G c η o g x y),
      Priced C x → Priced B (matrix e s) := by
  obtain ⟨B,hB,h⟩ := composition (dualMap_analytic s he η) hC
  exact ⟨B,hB,fun x _ e hx => h x e.first e.left hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor
end
