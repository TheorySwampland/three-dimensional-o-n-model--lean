module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Reserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum final component prices by rooting each connected support at one of its own sites. -/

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

theorem rooted {f : Finset Site → ℝ} (hH : 0 ≤ H) (hf : ∀ Y, 0 ≤ f Y)
    (h : ∀ x, ∑ Y ∈ pieces (lattice H) X with x ∈ Y, f Y * exp (3*Y.card) ≤ C) :
    ∑ Y ∈ pieces (lattice H) X, f Y ≤ X.card*C := by
  have he : ∑ Y ∈ pieces (lattice H) X, f Y ≤
      ∑ x ∈ X, ∑ Y ∈ pieces (lattice H) X with x ∈ Y, f Y * exp (3*Y.card) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun Y hy => ?_
    obtain ⟨x,hx⟩ := (Packet.piece_connected hH hy).1
    have hu := mem_powerset.mp (mem_filter.mp hy).1 hx
    refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ Y then f Y * exp (3*Y.card) else 0)
      (fun _ _ => ite_nonneg (mul_nonneg (hf _) (Real.exp_pos _).le) le_rfl) hu)
    rw [ite_eq_left hx]
    exact le_mul_of_one_le_right (hf Y) (Real.one_le_exp_iff.mpr (by positivity))
  exact he.trans ((sum_le_sum fun x _ => h x).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem Cheap.last (h : Cheap H L D₀ a s) (hH : 0 ≤ H) (ht : ‖t‖ ≤ s)
    (X : Finset Site) (N : ℕ) :
    ∑ Y ∈ pieces (lattice H) X, lastCost L D₀ N t Y ≤
      X.card*(fee H 3*(L*(1/4)^(N+1)*s)) := by
  have hL := h.unit
  have hf := fee_pos H 3
  exact (rooted hH (fun _ => norm_nonneg _)
    (h.weighted (X := X) (j := N+1) hH ht (fun _ _ => le_rfl))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht (by positivity)) hf.le) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
