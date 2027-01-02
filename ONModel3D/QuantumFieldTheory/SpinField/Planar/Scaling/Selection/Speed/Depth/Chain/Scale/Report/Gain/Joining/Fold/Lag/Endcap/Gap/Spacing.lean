module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Take integer radii in exact geometric progression. A separate intermediate wall fits between every pair and saves the reciprocal of the integer stride parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Critical Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed)

variable {m N L j d t i k n : ℕ} {p : Site}

def stride (t : ℕ) := 320*t^2

def level (d t : ℕ) : ℕ → ℕ
  | 0 => d
  | i+1 => stride t * level d t i

def middle (n t : ℕ) := 10*t^2*n

theorem stride_le (ht : 1 ≤ t) : 4 ≤ stride t := by
  have := Nat.pow_le_pow_left ht 2
  unfold stride
  omega

theorem level_eq (d t i : ℕ) : level d t i = stride t^i*d := by
  induction i with
  | zero => rw [level,pow_zero,one_mul]
  | succ i ih => rw [level,ih,pow_succ',Nat.mul_assoc]

theorem distinct (ht : 1 ≤ t) (d i : ℕ) : 4*level d t i ≤ level d t (i+1) :=
  Nat.mul_le_mul_right _ (stride_le ht)

theorem increasing (ht : 1 ≤ t) (hi : i ≤ k) (d : ℕ) : level d t i ≤ level d t k := by
  rw [level_eq,level_eq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := stride_le ht; omega) hi)

theorem first (ht : 1 ≤ t) (d i : ℕ) : d ≤ level d t i := by
  exact increasing ht (Nat.zero_le i) d

theorem spacing (ht : 1 ≤ t) (hn : 0 < n) :
    10*n ≤ middle n t ∧ Real.sqrt ((n:ℝ)/middle n t) ≤ (t:ℝ)⁻¹ := by
  have ha : 1 ≤ t^2 := Nat.pow_pos ht
  have hb : 10*n ≤ middle n t :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ha)
  have hm : 0 < (middle n t:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine ⟨hb,Real.sqrt_le_iff.mpr ⟨by positivity,(div_le_iff₀ hm).mpr ?_⟩⟩
  simp only [middle,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem wall (L d t i : ℕ) :
    width L*level d t (i+1) = 32*middle (width L * level d t i) t := by
  rw [level,middle,stride]
  ring

theorem remote (L d t i : ℕ) :
    32*(middle (width L * level d t i) t:ℝ) ≤ width L * (level d t (i+1) + 1:ℝ) := by
  rw [mul_add,mul_one]
  exact le_add_of_le_of_nonneg (by exact_mod_cast (wall L d t i).symm.le) (by positivity)

theorem placed (ht : 1 ≤ t) (h : Placed m N j d p)
    (hbound : ‖p‖ + (level d t k:ℝ) ≤ Relay.Layout.size m j) (hi : i ≤ k) :
    Placed m N j (level d t i) p :=
  ⟨h.exponent,h.large,⟨h.room.base,h.room.fits.trans (first ht d i)⟩,
    (add_le_add le_rfl (Nat.cast_le.mpr (increasing ht hi d))).trans hbound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
