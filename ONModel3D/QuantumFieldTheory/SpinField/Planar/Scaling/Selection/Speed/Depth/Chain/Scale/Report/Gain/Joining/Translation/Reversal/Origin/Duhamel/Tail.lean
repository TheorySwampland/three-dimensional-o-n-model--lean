module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a common real price truncate the signed pin series above a chosen positive fraction of the volume. The bound is independent of the pin, box and input vector. -/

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

theorem omit_high {d k : ℕ} {R₀ : ℝ} {f : ℕ → ℝ} (hs : HasSum (fun j => f (j+2)) R₀)
    (he : ∀ n, d ≤ n → ‖f n‖ ≤ 2*((1:ℝ)/2)^n) (hk : d ≤ k+2) :
    ‖R₀ - ∑ j ∈ range k, f (j+2)‖ ≤ ((1:ℝ)/2)^k := by
  rw [← hasSum_nat_add_iff' k] at hs
  have hh : HasSum (fun j : ℕ => 2*((1:ℝ)/2)^(j+k+2)) (((1:ℝ)/2)^k) := by
    have hh' := hasSum_geometric_two.mul_right (2*((1:ℝ)/2)^k*((1:ℝ)/2)^2)
    convert hh' using 1
    · ext j
      rw [pow_add,pow_add]
      ring
    ring
  exact hs.norm_le_of_bounded hh fun j => he _ (by omega)

theorem truncate {Z : ℝ} (hd : D.Natural) (ht : t ≠ 0)
    (hr : Precision.Seed.Rows S J U W K₁ K₂ t)
    (hK : Precision.Seed.allowance θ (K₁+K₂) ≤ B)
    (hv : ‖v‖ ≤ L * ‖t‖) (hc : max B (max 1 L) ≤ Z)
    (hc' : wordRate b θ B L ≤ Z)
    (hh : ∀ a j, ‖L₀ a j‖ ≤ Z^((box N).card+j)) {d k : ℕ}
    (ht' : tailRate A Z d * |t| ≤ 1/2) (hk : (box N).card ≤ d*(k+2))
    {f : Word A N → ℝ} (hf₀ : ∀ w, ‖f w - average O G f‖ ≤ 1)
    {R₀ : ℝ} (hs : HasSum (fun j => centered O G (Z₀) f (j+2)) R₀) :
    ‖R₀ - ∑ j ∈ range k, centered O G (Z₀) f (j+2)‖ ≤ ((1:ℝ)/2)^k := by
  have hC := D.one.trans ((le_max_left ..).trans hc)
  have hX : (box N).Nonempty := ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
  refine omit_high hs ?_ le_rfl
  intro j hj
  refine all_words hC ht' (hk.trans (Nat.mul_le_mul_left d hj)) hf₀ ?_
  exact fun w => cost_estimate D S v J U W w ha hb hf hu o y hd ht hr hX hK hv hc hc' hh j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
