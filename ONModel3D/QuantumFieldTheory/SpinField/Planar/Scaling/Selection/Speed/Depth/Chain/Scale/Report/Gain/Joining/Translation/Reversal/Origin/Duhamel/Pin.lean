module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Word

/-! Each fixed pin of the initial box has a series representation with the same real parameter and the actual experimental centering. Only the physical board reading is needed at the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Source)
open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (Displays onChart pinError pin)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Joining.Precision.Chart (valuation)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype A]
    {F : Frame κ} {η θ b : Wide} {R N : ℕ} {B r u : ℝ}
    (D : Bare F u r (box N) η θ B) (S : Source F u r θ V) (v : V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0})
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (hf : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    {K₁ K₂ L t : ℝ} {u₀ H δ : ℝ} {m n : ℕ}
    (C : Course F A m n u₀ r H δ)
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => Space F (r/2) r {0}) ℝ)
    (G : ↥(box N) → A → Space F (r/2) r {0})

local notation "L₀" => slice hf hu o y r (box N) η
local notation "V₀" => markedChart hf hu o y r (box N) η
local notation "G₀" => (fun (i : (box N)) a =>
  W i.val a + Precision.Seed.augmented J U W t i.val a (t,v))
local notation "Z₀" => (fun c => cost D S v J U W c ha hb hf hu o y t)
set_option maxHeartbeats 1500000

theorem pinned (hd : D.Natural) (hS : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (ho : Displays θ (onChart hf hu r (box N) η θ o y 0) O) (ht : t ≠ 0)
    (hr : Precision.Seed.Rows S J U W K₁ K₂ t)
    (hK : Precision.Seed.allowance θ (K₁+K₂) ≤ B)
    (hv : ‖v‖ ≤ L * ‖t‖) (hsmall : wordRate b θ B L * |t| ≤ 1/2)
    (hs : Summable fun j => ‖t^j • L₀ b j‖)
    (he : forecast (L₀) b t = V₀ b t)
    (hQ : ∀ w : Word A N, C.numerator (box N) w =
      Scaling.Selection.Letter.Period.Magnetic.N.eval _ (pressed D S v J U W t w ha hb) (V₀ b t))
    (hp : 0 < valuation O (G₀) (fun _ => 1))
    (hC : C.source (box N) (fun _ => 1) ≠ 0)
    (hR : box R ⊆ box N) (p : Word A R) :
    HasSum (centered O (G₀) (Z₀) (Joining.Translation.Reversal.Origin.pin hR p))
      (Joining.Translation.Reversal.Origin.pinError C O (G₀) R p * C.source (box N) (fun _ => 1)) := by
  refine pin_center C O (G₀) (Z₀) hp hC (fun w => ?_) hR p
  rw [hQ w]
  have hx : (box N).Nonempty := ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
  exact word D S v J U W w ha hb hf hu o y hd hS ho ht
    (pressed_summable D S v J U W t w ha hb hr hx hK hv hsmall ht) hs he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
