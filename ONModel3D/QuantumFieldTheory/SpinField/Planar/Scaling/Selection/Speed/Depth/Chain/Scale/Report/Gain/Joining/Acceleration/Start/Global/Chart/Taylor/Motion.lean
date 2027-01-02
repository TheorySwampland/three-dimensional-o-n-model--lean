module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor.Sample

/-! The terminal atom, the inverse matrix, and the disconnected table are priced together on all admissible real curves through the registered sheet. -/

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

theorem motion_price (g : G.Tables) (c : ℝ) (he : G.ends = F.ends) (η : Wide) (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ (x : ℝ → Table.Map F.Tone) (y : ℝ → Table.Map G.Tone)
      (e : Start.Local.Repricing F G c η o g x y) (v : ℝ → Fin d → ℝ),
      AnalyticAt ℝ v 0 → Priced C x → Priced C y → Priced C v →
      Priced B (column e s v) ∧ Priced B (matrix e s) ∧ Priced B (Transfer.RealArc.sample G g η y) := by
  obtain ⟨A,hA,u⟩ := column_price (g := g) (c := c) s he η hC
  obtain ⟨D,hD,t⟩ := dual_price (g := g) (c := c) s he η hC
  obtain ⟨R,hR,q⟩ := free_price g η hC
  refine ⟨max (max A D) R,hR.trans (le_max_right ..),?_⟩
  intro x y e v hv hx hy hw
  exact ⟨(u x y e v hv hx hw).mono (zero_le_one.trans hA)
      ((le_max_left ..).trans (le_max_left ..)),
    (t x y e hx).mono (zero_le_one.trans hD) ((le_max_right ..).trans (le_max_left ..)),
    (q y e.second e.right hy).mono (zero_le_one.trans hR) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor
end
