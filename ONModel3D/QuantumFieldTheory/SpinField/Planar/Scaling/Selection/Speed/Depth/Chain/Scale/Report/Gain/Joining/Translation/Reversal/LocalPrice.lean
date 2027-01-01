module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Reserve
import Mathlib.Tactic.Positivity

/-! Charge the reserve by counting each connected object at one occupied physical site. -/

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



theorem local_price (hH : 0 ≤ H) {p : Finset Site → ℝ}
    (hp : ∀ Y ∈ pieces (lattice H) X, 0 ≤ p Y)
    (h : ∀ x, ∑ Y ∈ pieces (lattice H) X with x ∈ Y, p Y ≤ B) :
    ∑ Y ∈ pieces (lattice H) X, p Y ≤ X.card*B := by
  have he : ∑ Y ∈ pieces (lattice H) X, p Y ≤
      ∑ x ∈ X, ∑ Y ∈ pieces (lattice H) X with x ∈ Y, p Y := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun Y hy => ?_
    obtain ⟨x,hx⟩ := (Packet.piece_connected hH hy).1
    have hu := mem_powerset.mp (mem_filter.mp hy).1 hx
    refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ Y then p Y else 0)
      (fun _ _ => ite_nonneg (hp _ hy) le_rfl) hu)
    rw [ite_eq_left hx]
  exact he.trans ((sum_le_sum fun x _ => h x).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem Singles.reserve (h : Singles H L D₀ j X z) (hc : Cheap H L D₀ a s)
    (hH : 0 ≤ H) (ht : ‖t‖ ≤ s) :
    ∑ Y ∈ pieces (lattice H) X, Vacuum.fee id card (charge t z) Y ≤ X.card := by
  have hl := hc.local_gas hH ht h
  have hL := hc.unit
  have hs := (norm_nonneg _).trans ht
  have hf := fee_pos H 3
  have hu : 2*(fee H 3*(L*s)) ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) (le_max_left ..)).trans hc.volume
  refine (local_price (B := 2*(fee H 3*(L*s))) hH hl.reserve.small.nonneg (by simpa only [id_eq] using hl.site)).trans ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
