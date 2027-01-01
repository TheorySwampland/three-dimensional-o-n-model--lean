module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Finite

/-! Support is preserved even away from the convergence ball. In the summable case read each finite covered sum directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Network Network.Flow Acceleration
open Precision.Circuit (Supported supported_step)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {κ : Type} {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a : ℕ} {U V : Finset Site} (g : Acceleration.Cluster.Scheme F u r H δ m a)
    (hp : Acceleration.Cluster.Paid F η a m H ε q)

theorem supported_run {x : Bundle.Pair F u r} (h : Supported q U x.1)
    (hv : ∀ i, x.1.1 i = 0 → x.2 i = 0)
    (hUV : ∀ i ∈ U, Block.index 0 m i ∈ V) :
    Supported q V ((Draw.expansion g η hp).series.run 0 x) := by
  let e := Draw.expansion g η hp
  let f := fun j => e.series.terms j (fun _ => ((0:ℝ),x))
  by_cases hs : Summable f
  · refine supported_step g η h hv ?_ hUV
    intro Y S hc hn
    have hh := hs.hasSum.mapL (Bundle.view F u r (q^2) Y)
    simp only [f,Bundle.Expansion.reading e hn] at hh
    exact hh.tsum_eq.symm.trans (Draw.finite_sum g η hp hc x)
  have hz : e.series.run 0 x = 0 := tsum_eq_zero_of_not_summable hs
  rw [show (Draw.expansion g η hp).series.run 0 x = 0 from hz]
  exact fun _ _ => map_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
