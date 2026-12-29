module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Exposure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Sign
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Exposure

/-! Freeze the active law before summing the spectator assignments. Swapping
replicas compares the pure observation against the mixed block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Terminal

open Filter NonGaussian QFTInfra.Foundation Collision
open Collision.Odd
open Collision.Replica hiding price pack
open Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Stress.Fusion.Odd
open Length.Return (Active)
open Probe (assign)
open Collision.Ring (scaled spinUnit_pos)

variable (S : Stack) (z : UnitFn) (n : ℕ) (Γ : Gauge) (P N A B : List Site) (p q : Site)

theorem block_bound {ν : State} (hν : Active ν) {L : ℝ} (hL : 0 < L) :
    |block (foldedAt S ν z n Γ L P N) A B p q true true| ≤
      block (foldedAt S ν z n Γ L P N) A B p q true false := by
  have hm : 0 < multiplier S ν z n Γ L P N A B :=
    div_pos (div_pos (div_pos (pow_pos (spinUnit_pos z n) _)
      (Layer.vacuum_pos ν _ _)) (pow_pos zero_lt_two _)) (pow_pos (Γ.pos hL) _)
  have ht := mul_le_mul_of_nonneg_left (Length.Return.Odd.pair_bound hν
    (Layer.total (S.field z n) Finset.univ) (A ++ P) (B ++ N) p q) hm.le
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm,mul_add,mul_add,
    block_pair,block_pair,block_pair,block_pair,
    show block (foldedAt S ν z n Γ L P N) A B p q false false = _ from
      block_swap S ν z n Γ L P N A B p q true true,
    show block (foldedAt S ν z n Γ L P N) A B p q false true = _ from
      block_swap S ν z n Γ L P N A B p q true false,
    ← two_mul, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp ht

theorem pure_le (S : Stack) {ν : State} (hν : Active ν)
    (z : UnitFn) (n : ℕ) (Γ : Gauge) {L : ℝ} (hL : 0 < L) (P N A B : List Site)
    (ha : A.length = B.length + 1) (hb : 0 < B.length) {R : ℝ} (hr : 0 ≤ R)
    (hm : ∀ U V : Legs, U.map Prod.snd = A → V.map Prod.snd = B → Mixed U V →
      |foldedAt S ν z n Γ L P N U V| ≤ R) :
    |foldedAt S ν z n Γ L P N (pack A) (pack B)| ≤ (2:ℝ)^(2*B.length) * R := by
  rcases A with _ | ⟨p,A⟩
  · simp at ha
  rcases A with _ | ⟨q,A⟩
  · simp only [List.length_cons, List.length_nil] at ha
    omega
  let I := (Fin A.length → Bool) × (Fin B.length → Bool)
  let i : I := (fun _ => true, fun _ => true)
  let F (a : Bool) (s : I) := foldedAt S ν z n Γ L P N
    ((true,p)::(a,q)::assign A s.1) (assign B s.2)
  have he (a : Bool) : (∑ j, F a j) = block (foldedAt S ν z n Γ L P N) A B p q true a := by
    rw [show (∑ j, F a j) = _ from Fintype.sum_prod_type (F a)]
    rfl
  have hi : |∑ j, F true j| ≤ ∑ j, F false j := by
    rw [he,he]
    exact block_bound S z n Γ P N A B p q hν hL
  have hc : 2 * (Fintype.card I : ℝ) = (2:ℝ)^(2*B.length) := by
    simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,← pow_add]
    rw [mul_comm,← pow_succ]
    congr 1
    simp only [List.length_cons] at ha
    omega
  rw [← full_block S ν z n Γ L P N p q A B,← hc]
  exact remove_one i (F true) (F false) hr hi
    (fun j hj => hm _ _ (by simp) (Probe.assign_snd _ _) (mixed_same p q A B j hj))
    (fun j => hm _ _ (by simp) (Probe.assign_snd _ _) (mixed_split p q _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Terminal
end
