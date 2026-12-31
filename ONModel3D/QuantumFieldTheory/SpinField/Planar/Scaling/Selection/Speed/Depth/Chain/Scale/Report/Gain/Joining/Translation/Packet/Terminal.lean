module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the top layer the exponential error price may be charged to every nonempty packet, including the partition function itself. -/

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

open Attach (Layers retained)
variable {z f z' : Reading} {b : Finset (Finset Site) → Reading} {w : Finset Site → ℂ}
    {R : Register Site} {j n k L : ℕ} {B c a K v : ℝ}

theorem empty_packet (H : ℝ) (S : Finset (Finset Site)) : ∅ ∈ packets H S :=
  mem_packets.mpr ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩

theorem terminal {q : ℝ} {d : Finset Site → ℝ}
    (hq : 1 ≤ q) (hd : ∀ X, 0 ≤ d X) (hb : 0 ≤ B)
    (hw : ∑ X ∈ S, q * d X ≤ Real.log (3/2))
    (hf : ∀ T ∈ packets H S, T ≠ ∅ → ‖f T‖ ≤ B * ∏ X ∈ T, d X) :
    q * ‖total H S f - f ∅‖ ≤ B/2 := by
  let W := fun X => q * d X
  have hq' := zero_le_one.trans hq
  have hp : ∀ X, 0 ≤ W X := fun X => mul_nonneg hq' (hd X)
  have he : exp (∑ X ∈ S, W X) ≤ 3/2 :=
    (Real.exp_le_exp.mpr hw).trans_eq (Real.exp_log (by norm_num))
  have hh : ∑ T ∈ S.powerset.erase ∅, ∏ X ∈ T, W X ≤ 1/2 := by
    rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset S)),prod_empty,← prod_one_add]
    rw [Real.exp_sum] at he
    have ha := (prod_le_prod₀ (s := S) (f := fun i => 1 + W i)
      (fun i _ => add_nonneg zero_le_one (hp i))
      (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)).trans he
    linarith only [ha]
  rw [total,← sum_erase_eq_sub (empty_packet H S)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq').trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh hb).trans_eq (by ring))
  rw [mul_sum,mul_sum]
  have hs : (packets H S).erase ∅ ⊆ S.powerset.erase ∅ :=
    erase_subset_erase _ (filter_subset _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun T _ _ => mul_nonneg hb (prod_nonneg fun _ _ => hp _)))
  refine sum_le_sum fun T hT => ?_
  obtain ⟨hn,ht⟩ := mem_erase.mp hT
  have h₁ : q ≤ q ^ T.card := by
    simpa only [pow_one] using
      pow_le_pow_right₀ hq (show 1 ≤ T.card from card_pos.mpr (ne_empty_iff_nonempty.mp hn))
  refine (mul_le_mul h₁ (hf T ht hn) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_left_comm]
  simp only [W,prod_mul_distrib,prod_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
