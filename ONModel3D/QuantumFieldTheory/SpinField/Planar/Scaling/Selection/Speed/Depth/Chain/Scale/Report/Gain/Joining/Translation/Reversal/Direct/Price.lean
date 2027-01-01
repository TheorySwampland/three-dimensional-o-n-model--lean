module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Small
import Mathlib.Tactic.Positivity

/-! Charge the last ordinary layer after restoring the occupied powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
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

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}


structure End (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (z : Reading)
    (t : ℂ) (cost : Finset Site → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ cost X
  small : ∑ X ∈ labels H U (N+1), exp (c*N)*cost X ≤ Real.log (3/2)
  bound : ∀ T ∈ packets H (labels H U (N+1)), T ≠ ∅ →
    ‖Packet.restore t (rise m H U z t N) T‖ ≤ ∏ X ∈ T, cost X

def Unpriced (m : ℕ) (H : ℝ) (U : ℕ → Finset Site)
    (g : Finset Site → ℂ) (t : ℂ) (L D₀ : ℝ) (j : ℕ) :=
  ∀ T ∈ packets H (labels H U (j+1)), T ≠ ∅ →
    ‖rise m H U (read g) t j T‖ ≤ ∏ X ∈ T, ‖feeAt L D₀ (j+1) X‖

open Precision.Count (fee fee_pos)
variable {L D₀ a K : ℝ} {g : Finset Site → ℂ}

theorem Unpriced.restore (h : Unpriced m H U g t L D₀ N)
    (hd : D ∈ packets H (labels H U (N+1))) (hne : D ≠ ∅) :
    ‖Packet.restore t (rise m H U (read g) t N) D‖ ≤ ∏ X ∈ D, lastCost L D₀ N t X := by
  rw [Packet.restore,norm_mul,norm_pow,mul_comm]
  simp only [lastCost,Packet.weight,norm_mul,norm_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_right (h D hd hne) (by positivity)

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
