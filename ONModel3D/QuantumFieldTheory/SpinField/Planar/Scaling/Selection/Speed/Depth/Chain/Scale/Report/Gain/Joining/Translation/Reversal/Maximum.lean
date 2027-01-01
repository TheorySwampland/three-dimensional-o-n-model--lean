module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Shell
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Positivity

/-! Use an auxiliary disk while holding the entire scalar table fixed at its physical value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



theorem Singles.column_le (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (hs : 0 < s) (hs' : s ≤ 1) (ht : ‖t‖ ≤ s)
    (hx : X.Nonempty) (Y : Finset Site) :
    ‖column t (gas H z) X Y‖ * Reversal.raw H L D₀ j Y ≤
      (1/4)^j * columnFee L D₀ s ^ X.card := by
  let F (w : ℂ) := column w (gas H z) X Y * (Reversal.raw H L D₀ j Y : ℂ)
  have he (w : ℂ) : ‖F w‖ = ‖column w (gas H z) X Y‖ * Reversal.raw H L D₀ j Y := by
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg raw_nonneg]
  have hd : DifferentiableOn ℂ F (closedBall 0 s) := by
    intro w hw
    have hg : Local w X (fun _ => gas H z) := fun _ _ => analyticAt_const
    have hy : Local w X (fun _ => basis Y) := fun _ _ => analyticAt_const
    have hr := h.regular hc hH (show ‖w‖ ≤ s by simpa using hw)
    exact ((hg.divide hy hr X Subset.rfl).mul
      (analyticAt_const (v := (Reversal.raw H L D₀ j Y : ℂ)))).differentiableAt.differentiableWithinAt
  rw [← he]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (DifferentiableOn.diffContOnCl (hd.mono closure_ball_subset_closedBall)) ?_ ?_
  · rw [frontier_ball _ hs.ne']
    intro w hw
    rw [he]
    exact h.shell hc hH hs hs' (by simpa using hw) hx Y
  rw [closure_ball _ hs.ne']
  simpa using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
