module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Footprint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Center

/-! Sum the first forcing against the observed word. Centering with the experimental mean removes no extra factor because the forcing on the actual vacuum is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Source)
open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (Displays onChart initial_sum)
open scoped Classical Topology

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ b : Wide} {X : Finset Site} {B r u : ℝ}
    (D : Bare F u r X η θ B) (S : Source F u r θ V) (v : V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (c : ↥X → A)
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (hf : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    {t : ℝ}

local notation "L₀" => slice hf hu o y r X η
local notation "D₀" => tighten (marked D) ha hb
local notation "μ" => labelledSource S v J U W t c
local notation "V₀" => markedChart hf hu o y r X η
set_option maxHeartbeats 1200000

open Acceleration.Support (point unit)
open Joining.Translation.Reversal.Direct.Stack (Symmetric)

variable [Fintype A]

theorem summed_first (hd : D.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (t : ℝ) (f : (↥X → A) → ℝ) :
    (∑ c, cost D S v J U W c ha hb hf hu o y t 1 * f c) =
      t * N.eval _ (mass S W hb f) (discrepancyTable hf hu o y D b) := by
  rw [mass,map_sum,map_sum,_root_.sum_apply,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [cost_one D S v J U W c ha hb hf hu o y hd hs,map_smul,map_smul,_root_.smul_apply,
    smul_eq_mul,mul_assoc,mul_comm _ (f c)]

theorem centered_first (hd : D.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (hi : ∀ i, ∑ a, W i a = point θ (unit F (r/2) r {0}))
    (h₀ : N.eval _ (point b (unit F u r X)) (discrepancyTable hf hu o y D b) = 0)
    (he : Symmetric b (discrepancyTable hf hu o y D b))
    {R : Finset Site} (hR : R ⊆ X) (p : ↥R → A) (t a : ℝ) :
    (∑ c, cost D S v J U W c ha hb hf hu o y t 1 * (prescribe hR p c - a)) =
      t * N.eval _ (fixedGraph S W hR p hb) (discrepancyTable hf hu o y D b) := by
  have hz := summed_first D S v J U W ha hb hf hu o y hd hs t (fun _ => 1)
  simp only [mul_one,mass_vacant S W hb hi,h₀,mul_zero] at hz
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  rw [summed_first D S v J U W ha hb hf hu o y hd hs,
    mass_fixed S W hR p hb hi _ he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
