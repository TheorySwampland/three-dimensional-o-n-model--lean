module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Small
import Mathlib.Tactic.Positivity

/-! Single-support regularity and the terminal estimate depend only on the actual averaged table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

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

theorem Unpriced.legal (h : ∀ j < N, Unpriced m H U g t L D₀ j)
    (hc : Cheap H L D₀ a s) (hH : 0 ≤ H) (ht : ‖t‖ ≤ s) :
    Legal m H U N (read g) t := by
  intro j hj
  refine pressure_regular hH (hc.local_gas (j := j+1) hH ht ?_)
  intro Y hy
  have hp : Acceleration.Register.Packet H {Y} := by
    refine ⟨?_,?_⟩
    · simpa using Packet.piece_connected hH hy
    intro X hx Z hz he
    exact (he ((mem_singleton.mp hx).trans (mem_singleton.mp hz).symm)).elim
  have hm := mem_packets.mpr ⟨singleton_subset_iff.mpr hy,hp⟩
  simpa only [prod_singleton] using h j hj {Y} hm (singleton_nonempty _).ne_empty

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
