module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Sample

/-! One analytic continuation of the whole moving scalar table serves every finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Acceleration.Scalar (Hull embed test test_norm test_embed)
open Shield.Frontier.Letter.Activation.Record
open Real (exp)

structure Window (v : ℝ → Tape) where
  field : ℂ → Hull Tape
  radius : ℝ
  bound : ℝ
  positive : 0 < radius
  regular : ∀ z ∈ ball (0:ℂ) radius, AnalyticAt ℂ field z
  bounded : ∀ z ∈ ball (0:ℂ) radius, ‖field z‖ ≤ bound
  real : ∀ x : ℝ, field x = embed Tape (v x)

theorem window {v : ℝ → Tape} (hv : AnalyticAt ℝ v 0) : Nonempty (Window v) := by
  have hh : AnalyticAt ℝ (Function.uncurry (fun t (_ : ℝ) => v t)) 0 :=
    hv.comp_of_eq (ContinuousLinearMap.fst ℝ ℝ ℝ |>.analyticAt 0) rfl
  obtain ⟨f,hf⟩ := Scalar.form hh
  let i := ContinuousLinearMap.inl ℂ ℂ (Hull ℝ)
  have ht : AnalyticAt ℂ (Function.uncurry f) (i 0) := by rw [map_zero]; exact hf.analytic
  have ha : AnalyticAt ℂ (fun z => f z 0) 0 := ht.comp
    (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ) (F := ℂ × Hull ℝ) i 0)
  have hb := ha.continuousAt.tendsto.norm.eventually_le_const
    (show ‖f 0 0‖ < ‖f 0 0‖ + 1 by exact lt_add_one _)
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hb)
  exact ⟨⟨fun z => f z 0,s,‖f 0 0‖ + 1,hs,fun _ hz => (he hz).1,fun _ hz => (he hz).2,
    fun x => by simpa only [map_zero] using hf.read x 0⟩⟩

theorem repriced {G : Frame κ} {c : ℝ} {o : F.Tables} {b : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o b x y) :
    Nonempty (Window (Start.Transfer.RealArc.sample G b η y)) :=
  window (Start.Transfer.RealArc.sample_analytic e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
