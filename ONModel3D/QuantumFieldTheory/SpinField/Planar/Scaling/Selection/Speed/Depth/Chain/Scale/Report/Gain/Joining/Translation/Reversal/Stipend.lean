module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The original activity is used before extracting powers from the scalar packet. Its norm has a single factor of the disk radius. -/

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



open Network Network.Flow
open Acceleration.Support (Space Fiber)
open Acceleration.Scalar (Hull)
open Precision.Forest (totalPrice operator operator_norm operator_point)

variable {ι : Type} {Φ : Frame ι} {η : Wide} {T : Finset (Finset Site)}
    {ω : Finset Site → ℂ} {v₀ : ℂ}

variable {G : ℂ → Finset Site → ℂ} {F : ℂ → ℂ}

open Acceleration.Bundle (Activity view)
variable {A : ℝ} {y : Hull (Activity Φ u r)}

theorem slot_payment (hA : 0 < A) (hs : 0 < s) (hL : 0 < L) (ht : ‖t‖ = s)
    (hx : X.Nonempty)
    (hy : ‖y‖ ≤ L*s*(1/4)^j) :
    2*‖slot Φ u r A X y‖ ≤
      ‖Packet.weight (feeAt (8*L) (A⁻¹/s) (j+1)) t X‖ := by
  refine le_trans (mul_le_mul_of_nonneg_left ((slot_bound hA X).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))) zero_le_two) ?_
  have he : s^X.card = s*s^(X.card-1) := by rw [← pow_succ',Nat.sub_add_cancel (card_pos.mpr hx)]
  rw [Packet.weight,norm_mul,norm_pow,ht,he,feeAt,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),pow_succ (1/4:ℝ),div_pow A⁻¹ s]
  have hp := pow_pos hs (X.card-1)
  field_simp
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
