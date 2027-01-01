module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Terms
import Mathlib.Tactic.Ring

/-! The empty branch uses no extra scale choice. Every other continuation loses at least one order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

variable {h e n l : ℕ}

def slots (h e l n k : ℕ) := Fintype.card (Code l e h) * (n*h+1)^k

theorem slots_code (hn : n ≤ l+1) (hj : j ≤ k) :
    slots h e l n j ≤ Fintype.card (Code l (e+k) h) := by
  simp only [slots,Code,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  rw [pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.mul_le_mul_right h hn)) _).trans (Nat.pow_le_pow_right (by omega) hj))

theorem slots_succ (h e l n k : ℕ) :
    slots h e l n (k+1) + h * slots h e l n k ≤ slots h e l (n+1) (k+1) := by
  unfold slots
  rw [pow_succ,pow_succ]
  have hp := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right h (Nat.le_succ n)) 1) k
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (Fintype.card (Code l e h))
    (Nat.mul_le_mul_right ((n+1)*h+1) hp))
  ring

theorem slots_active (hc : (active m H S D M k).card ≤ h) :
    ∑ V ∈ active m H S D M k, slots h e l n (k - size V) ≤ slots h e l (n+1) k := by
  rw [← add_sum_erase _ _ (empty_active m H S D M k)]
  have hu (V : Finset (Finset Site)) (hv : V ∈ (active m H S D M k).erase ∅) :
      1 ≤ size V ∧ size V ≤ k := by
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    exact ⟨(card_pos.mpr (ne_empty_iff_nonempty.mp hn)).trans_le (card_le_size (active_packet hv)),
      (mem_active.mp hv).2.2⟩
  rw [show size ∅ = 0 by simp [size],Nat.sub_zero]
  cases k with
  | zero =>
    rw [sum_eq_zero (fun V hv => by have := hu V hv; omega),add_zero]
    simp only [slots,pow_zero,le_refl]
  | succ k =>
    refine le_trans ?_ (slots_succ h e l n k)
    refine Nat.add_le_add_left ?_ _
    have he : ((active m H S D M (k+1)).erase ∅).card ≤ h := (card_erase_le ..).trans hc
    refine le_trans ?_ (Nat.mul_le_mul_right _ he)
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun V hv => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) ?_)
    have := hu V hv
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
