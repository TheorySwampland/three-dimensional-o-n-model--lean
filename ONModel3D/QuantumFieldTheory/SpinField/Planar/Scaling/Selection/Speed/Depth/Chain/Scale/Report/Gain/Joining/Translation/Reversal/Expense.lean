module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Schedule
import Mathlib.Tactic.Positivity

/-! Choose the radius once before varying the physical window and the number of contractions. -/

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

theorem cheap_near (H : ℝ) (m : ℕ) (hL : 0 < L) (hd : 0 < D₀) (κ : ℝ) :
    ∃ a : ℝ, ∀ᶠ s : ℝ in 𝓝 0, Cheap H L D₀ a s ∧
      2*capacity H*tariff m H L κ*s ≤ 1 := by
  let a := 3-Real.log ((1/2)/constant H)
  have hc : 0 < constant H := zero_lt_one.trans_le (Precision.Count.one_le_constant _)
  have ha : constant H * exp (3-a) ≤ 1/2 := by
    rw [show 3-a = Real.log ((1/2)/constant H) by unfold a; rw [sub_sub_cancel],
      Real.exp_log (by positivity),mul_div_cancel₀ _ hc.ne']
  have hs : ContinuousAt (fun s : ℝ => D₀*s*exp a) 0 :=
    (continuousAt_const.mul continuousAt_id).mul continuousAt_const
  have ht : ContinuousAt (fun s : ℝ => degree H * (2*(fee H 3*(L*s)))) 0 :=
    continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_const.mul continuousAt_id)))
  have hu : ContinuousAt (fun s : ℝ => 2*capacity H*tariff m H L κ*s) 0 :=
    continuousAt_const.mul continuousAt_id
  refine ⟨a,?_⟩
  filter_upwards [hs.tendsto.eventually (gt_mem_nhds (show _ < (1:ℝ) by simp)),
    ht.tendsto.eventually (gt_mem_nhds (show _ < (1:ℝ) by simp)),
    hu.tendsto.eventually (gt_mem_nhds (show _ < (1:ℝ) by simp))] with s h₁ h₂ h₃
  exact ⟨⟨hL,hd,ha,le_of_lt h₁,le_of_lt h₂⟩,le_of_lt h₃⟩

theorem Cheap.tariff (h : Cheap H L D₀ a s) (hH : 0 ≤ H) (ht : t ∈ ball (0:ℂ) s) :
    Packet.Tariff m H U (N+1) (Packet.fixed (feeAt L D₀)) t (Reversal.tariff m H L κ * ‖t‖) := by
  have hs : ‖t‖ < s := by simpa using ht
  exact (h.prices ((norm_nonneg _).trans hs.le) le_rfl).tariff hH ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
