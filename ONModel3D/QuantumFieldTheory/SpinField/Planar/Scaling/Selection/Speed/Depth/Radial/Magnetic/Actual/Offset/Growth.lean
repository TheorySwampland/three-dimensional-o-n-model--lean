module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed powers of the panel width and each time horizon
cost arbitrarily small exponential growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open scoped Topology Classical

variable {m d n M N B H L t a : ℕ} {c C δ ε : ℝ}

theorem gain_product (hC : 0 ≤ C) (h : C ≤ gain δ L) (he : ε ≤ c) :
    C * gain ε L ≤ gain (δ+c) L := by
  rw [gain_add]
  exact mul_le_mul h (gain_mono he _) (gain_pos ..).le (hC.trans h)

theorem gain_constant (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, C ≤ gain δ L := by
  simpa only [room,pow_zero,Nat.cast_one,mul_one] using polynomial 0 C hδ

theorem gain_later (C : ℝ) (h : ε < δ) :
    ∀ᶠ L : ℕ in atTop, C * gain ε L ≤ gain δ L := by
  filter_upwards [gain_constant C (sub_pos.mpr h)] with L hL
  exact (mul_le_mul_of_nonneg_right hL (gain_pos ε L).le).trans_eq
    ((gain_add _ _ _).symm.trans (by rw [sub_add_cancel]))

theorem gain_sum (δ ε : ℝ) (L : ℕ) :
    gain δ L + gain ε L ≤ 2*gain (max δ ε) L := by
  rw [two_mul]
  exact add_le_add (gain_mono (le_max_left ..) _) (gain_mono (le_max_right ..) _)

theorem absorb (B a : ℕ) (C : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, C * (1+(room B L:ℝ))^a ≤ gain δ L := by
  filter_upwards [polynomial (B*a) (C * 2^a) hδ] with L h
  have hl : (1:ℝ) ≤ room B L := Nat.one_le_cast.mpr (room_one ..)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+(room B L:ℝ) ≤ 2*(room B L:ℝ)) a) hC).trans ?_
  rw [mul_pow,← mul_assoc]
  simpa only [room,pow_mul,Nat.cast_pow] using h

theorem charge (B a : ℕ) (C : ℝ) (hC : 0 ≤ C) (h : ε < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ n ≤ room B L,
      C * (1+(n:ℝ))^a * gain ε L ≤ gain δ L := by
  filter_upwards [absorb B a C hC (sub_pos.mpr h)] with L hL n hn
  have hl := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (Nat.cast_le.mpr hn)) a) hC).trans hL
  exact (mul_le_mul_of_nonneg_right hl (gain_pos ε L).le).trans_eq
    ((gain_add _ _ _).symm.trans (by rw [sub_add_cancel]))

theorem quadratic (hc : 0 < c) (B ε : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ n ≥ L^2, gain B L * exp (-(c*n)) ≤ gain ε L := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((B-ε)/c)] with L h n hn
  have hl := (div_le_iff₀ hc).mp h
  have he : (L:ℝ)^2 ≤ n := by exact_mod_cast hn
  rw [gain,gain,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left he hc.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
