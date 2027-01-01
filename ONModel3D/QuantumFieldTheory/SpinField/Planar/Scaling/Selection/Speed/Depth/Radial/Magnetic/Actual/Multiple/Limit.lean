module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Width
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential bounds for the radius, support and the lattice
multiple used in sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open Offset (gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant quadratic)
open scoped Topology Classical

variable {m d n M N B H J L h r a : ℕ} {c C δ ε : ℝ}

def limit (B L : ℕ) := ⌊gain B L⌋₊

theorem limit_le (B L : ℕ) : (limit B L:ℝ) ≤ gain B L :=
  Nat.floor_le (Offset.gain_pos ..).le

theorem le_limit : n ≤ limit B L ↔ (n:ℝ) ≤ gain B L :=
  Nat.le_floor_iff (Offset.gain_pos ..).le

theorem limit_mono (h : B ≤ H) (L : ℕ) : limit B L ≤ limit H L :=
  le_limit.mpr ((limit_le ..).trans (gain_mono (Nat.cast_le.mpr h) _))

theorem limit_one (B L : ℕ) : 1 ≤ limit B L :=
  le_limit.mpr (by rw [Nat.cast_one]; exact gain_one (Nat.cast_nonneg _) _)

theorem scale_up (B M : ℕ) :
    ∀ᶠ L : ℕ in atTop, M*limit B L ≤ limit (B+1) L := by
  filter_upwards [gain_later M (show (B:ℝ) < ((B+1:ℕ):ℝ) by simp)] with L hL
  rw [le_limit,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (limit_le ..) (Nat.cast_nonneg _)).trans hL

theorem square (B : ℕ) : ∀ᶠ L : ℕ in atTop, L^2 ≤ limit (B+1) L := by
  filter_upwards [Offset.polynomial 2 1 (by positivity : 0 < ((B+1:ℕ):ℝ))] with L hL
  rw [one_mul] at hL
  exact le_limit.mpr ((Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.le_add_left L 1) _)).trans hL)

theorem multiple (b : ℕ) (hh : h ≤ H*L) :
    (b^h:ℕ) ≤ limit (b*H) L := by
  rw [le_limit,Nat.cast_pow]
  have hb : (b:ℝ) ≤ exp b := by linarith only [add_one_le_exp (b:ℝ)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hb h).trans ?_
  rw [← exp_natCast_mul,gain,Nat.cast_mul,exp_le_exp,mul_comm (h:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (Nat.cast_nonneg _)

theorem product (h : M ≤ limit B L) (h' : N ≤ limit H L) :
    M*N ≤ limit (B+H) L := by
  rw [le_limit,Nat.cast_mul,Nat.cast_add,gain_add]
  exact mul_le_mul (le_limit.mp h) (le_limit.mp h') (Nat.cast_nonneg _) (Offset.gain_pos ..).le

theorem stretch (b B H : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ h ≤ H*L, ∀ v ∈ box B,
    b^h • v ∈ box (limit (b*H+1) L) := by
  filter_upwards [scale_up (b*H) B] with L hL h hh v hv
  rw [Critical.mem_box_norm]
  refine norm_nsmul_le.trans ?_
  rw [Critical.mem_box_norm] at hv
  rw [mul_comm]
  exact (mul_le_mul hv (Nat.cast_le.mpr (multiple b hh))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (by exact_mod_cast hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
