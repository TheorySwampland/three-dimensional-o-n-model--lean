module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Schedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Return the terminal price to the raw parameter. This includes the one-slot read when no ordinary activities remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)


open Translation.Reversal (rise descend Legal Final)
open Translation.Packet (branches remainder nextMark scale)
variable {U : ℕ → Finset Site} {j N : ℕ} {z b : Reading}
    {w : ℕ → Finset Site → ℂ} {α : ℂ}

open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Scalar (Hull)
open Precision.Forest (Read totalPrice operator)
open Translation.Reversal (extend feeAt lastCost)

variable {κ : Type} {Φ : Frame κ} {B L D₀ : ℝ}

def Observed (Φ : Frame κ) (w : Finset Site → ℂ) (T : Finset (Finset Site))
    (y : ℝ) (v : ℂ) : Prop :=
  ∃ (u r : ℝ) (η : Wide) (e : Fin T.card ≃ ↥T) (P : Fin (T.card+1) → Finset Site)
    (R : Precision.Forest.Read (totalPrice Φ u r P η)) (x : ∀ i, Hull (Space Φ u r (P i))),
    2*‖x 0‖ ≤ y ∧ (∀ i : Fin T.card, 2*‖x i.succ‖ ≤ ‖w (e i).val‖) ∧
    v = extend (operator R) x

theorem Observed.bound {y : ℝ} {v : ℂ} {w : Finset Site → ℂ}
    (h : Observed Φ w T y v) : ‖v‖ ≤ y * ∏ X ∈ T, ‖w X‖ := by
  obtain ⟨u,r,η,e,Q,R,x,h₀,hx,he⟩ := h
  rw [he]
  exact operator_bound e R x h₀ hx

theorem finish {y : ℝ}
    (hh : ‖b T‖ ≤ y * ∏ X ∈ T, ‖feeAt L D₀ (N+1) X‖)
    (hα : ‖α‖*y ≤ B/4) :
    ‖α * Translation.Packet.restore t b T‖ ≤ B/4 * ∏ X ∈ T, lastCost L D₀ N t X := by
  simp only [Translation.Packet.restore,lastCost,Translation.Packet.weight,norm_mul,
    norm_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (pow_nonneg (norm_nonneg t) (size T))) (norm_nonneg α)).trans ?_
  unfold size
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hα (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
