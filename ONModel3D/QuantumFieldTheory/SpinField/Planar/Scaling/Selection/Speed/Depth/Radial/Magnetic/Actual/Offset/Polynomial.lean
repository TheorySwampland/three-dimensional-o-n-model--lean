module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical bounds used uniformly across the logarithmic
ancestry of a displaced cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open scoped Topology Classical

variable {m d n M N B H L t a : ℕ} {c C δ ε : ℝ}

theorem room_one (B L : ℕ) : 1 ≤ room B L := one_le_pow₀ (by omega)

theorem room_sum (hL : 1 ≤ L) (hn : n ≤ room B L) (hm : m ≤ room B L) :
    n+m ≤ room (B+1) L := by
  rw [room,pow_succ]
  exact (show n+m ≤ room B L*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))

theorem room_mul (hn : n ≤ room B L) (hm : m ≤ room H L) : n*m ≤ room (B+H) L := by
  rw [room,pow_add]
  exact Nat.mul_le_mul hn hm

theorem room_base (hB : 1 ≤ B) (hn : n ≤ L) : n ≤ room B L :=
  (show n ≤ room 1 L by simpa [room] using hn.trans (Nat.le_add_left _ 1)).trans (room_mono hB _)

theorem depth_bound (hm : m+34 ≤ L) : depth m L ≤ room 3 L := by
  have hn : L ≤ room 1 L := room_base le_rfl le_rfl
  refine room_sum (by omega) (room_base (by decide) hm) ?_
  rw [sq]
  exact room_mul hn hn

def wider (B : ℕ) := B+6

theorem after_bound (hm : m+34 ≤ L) (hd : span d ≤ L) (hn : n ≤ room B L) :
    after m d n L ≤ room (wider B) L := by
  have hl : 1 ≤ L := by omega
  have hu := room_sum hl (hn.trans (room_mono (Nat.le_succ B) L))
    (room_base (by omega : 1 ≤ B+1) (by omega : m ≤ L))
  have ht := room_mul (room_base le_rfl hd) hu
  exact room_sum hl (ht.trans (room_mono (by omega : 1+(B+1+1) ≤ B+5) L))
    ((depth_bound hm).trans (room_mono (by omega : 3 ≤ B+5) L))

theorem travel (hm : m+34 ≤ L) (hb : B ≤ L) (hn : n ≤ room B L) :
    n+B*L*depth m L ≤ room (wider B) L := by
  have ht := room_mul (room_mul (room_base le_rfl hb) (room_base le_rfl le_rfl))
    (depth_bound hm)
  exact room_sum (by omega) (hn.trans (room_mono (by omega : B ≤ B+5) L))
    (ht.trans (room_mono (by omega : 1+1+3 ≤ B+5) L))

theorem polynomial (B : ℕ) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, C * (room B L:ℝ) ≤ gain δ L := by
  have h := (isLittleO_pow_exp_pos_mul_atTop B hδ).comp_tendsto
    (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [(h.const_mul_left (exp δ * C)).bound one_pos] with L hL
  change ‖exp δ * C * (1+(L:ℝ))^B‖ ≤ 1 * ‖exp (δ*(1+(L:ℝ)))‖ at hL
  rw [one_mul,Real.norm_of_nonneg (exp_pos _).le,mul_add δ,mul_one,exp_add,mul_assoc] at hL
  simpa only [room,gain,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using!
    (le_of_mul_le_mul_left ((le_abs_self _).trans hL) (exp_pos δ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
