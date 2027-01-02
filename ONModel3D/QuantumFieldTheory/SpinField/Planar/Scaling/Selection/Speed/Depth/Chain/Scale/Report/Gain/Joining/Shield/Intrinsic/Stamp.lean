module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Solution

/-! The printed physical value is independent of the numbering of a legal tuned diagram. Use uniqueness of the actual tree evaluation, without identifying its chosen word code. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ}
    {W : Values}

open Calibration.High (weight)
open Calibration.High.Interpret (Stamp)
open Acceleration.Support (Carrier)
variable {G : Frame κ} {a c u r : ℝ} {X : Finset Site}

theorem Symmetric.local (h : Symmetric F W) : Diamond.Natural F u r X W :=
  fun _ _ hw hz he => h _ _ ⟨hw.1,hw.2.1⟩ ⟨hz.1,hz.2.1⟩ he

theorem Symmetric.reweight (h : Symmetric F W) (hf : Fit F) (a : ℝ) :
    Symmetric F (Calibration.High.weight a W) := by
  intro w z hw hz he
  rw [Calibration.High.weight,Calibration.High.weight,h _ _ hw hz he,count_nodes hf hw.legal,count_nodes hf hz.legal,he]

theorem Symmetric.recover (h : Symmetric F (Calibration.High.weight a W)) (hf : Fit F) (ha : 0 < a) :
    Symmetric F W := by
  intro w z hw hz he
  have hv := h _ _ hw hz he
  rw [Calibration.High.weight,Calibration.High.weight,count_nodes hf hw.legal,count_nodes hf hz.legal,he] at hv
  exact mul_left_cancel₀ (pow_pos ha _).ne' hv

variable [Fintype κ]

theorem printed (hf : Fit F) {b : Mark.Book κ} {L : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)} (hp : b.Printed L D F W) : Symmetric F W := by
  intro w z hw hz he
  have h₁ := b.evaluates L D hf hw.legal
  have h₂ := b.evaluates L D hf hz.legal
  rw [he] at h₁
  rw [b.state_eq L D hp hw.legal hw.tuned,b.state_eq L D hp hz.legal hz.tuned,
    h₁.unique h₂ hf.one F.ratio_ge]

theorem stamped {η : Wide} {γ : ℝ} {h : Slot.Room F u η γ}
    {o : F.Tables} {x : Table.Map F.Tone} (p : Stamp h a o x) :
    Symmetric F (Flow.value F.cost F.period_pos (F.put o η.width x) η.width) := by
  rw [p.reads]
  exact (printed h.fit p.printed).reweight h.fit a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
