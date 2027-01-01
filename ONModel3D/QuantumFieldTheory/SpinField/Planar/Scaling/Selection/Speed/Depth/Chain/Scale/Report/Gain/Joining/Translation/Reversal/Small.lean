module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Unpriced
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the entire last partition on a bounded final set, uniformly for all sufficiently long depths. -/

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

theorem final_small (H L s K c : ℝ) (hc : c ≤ Real.log 2) :
    ∀ᶠ N : ℕ in atTop, exp (c*N)*(K*(fee H 3*(L*(1/4)^(N+1)*s))) ≤ Real.log (3/2) := by
  have h : exp c * (1/4) < 1 := by
    have ht : exp c ≤ 2 := (Real.exp_le_exp.mpr hc).trans_eq (Real.exp_log (by norm_num))
    exact (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 1/4)).trans_lt (by norm_num)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).mul_const
    (K*fee H 3*L*(1/4)*s)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 3/2)))] with N hN
  rw [mul_comm c,Real.exp_natCast_mul,pow_succ]
  refine le_trans (le_of_eq ?_) (le_of_lt hN)
  simp only [mul_pow]
  ring

theorem Unpriced.end_of_small (h : Unpriced m H U g t L D₀ N)
    (hc : Cheap H L D₀ a s) (hH : 0 ≤ H) (ht : ‖t‖ ≤ s)
    (hu : ((U (N+1)).card:ℝ) ≤ K)
    (hs : exp (c*N)*(K*(fee H 3*(L*(1/4)^(N+1)*s))) ≤ Real.log (3/2)) :
    End m H U N (read g) t (lastCost L D₀ N t) c := by
  refine ⟨fun _ => norm_nonneg _,?_,fun _ hd he => h.restore hd he⟩
  rw [← mul_sum]
  have hL := hc.unit
  have hf := fee_pos H 3
  have hs₀ := (norm_nonneg _).trans ht
  exact (mul_le_mul_of_nonneg_left ((hc.last hH ht (U (N+1)) N).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))) (Real.exp_pos _).le).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
