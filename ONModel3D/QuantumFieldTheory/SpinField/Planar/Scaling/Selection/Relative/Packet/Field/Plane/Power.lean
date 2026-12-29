module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a common aperture that separates two translated letter
cylinders by a fixed relative distance. At shorter separations the
ordinary second moment pays for the same power estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem aperture {n : ℕ} {i : Site} (h : 32*((n:ℝ)+1) < 1+‖i‖) :
    ∃ N : ℕ, n ≤ N ∧ (Model.ball N).val + (Model.ball N).val < ‖i‖ ∧
      1+‖i‖ ≤ 32*((N:ℝ)+1) := by
  let N := ⌊(1+‖i‖)/16⌋₊
  have hu : (N:ℝ) ≤ (1+‖i‖)/16 := Nat.floor_le (by positivity)
  have hl : (1+‖i‖)/16 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨N,?_,?_,?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ N by linarith only [hl,h,Nat.cast_nonneg (α := ℝ) n])
  · change 2*((N:ℝ)+1) + 2*((N:ℝ)+1) < ‖i‖
    linarith only [hu,h,Nat.cast_nonneg (α := ℝ) n]
  linarith only [hl,Nat.cast_nonneg (α := ℝ) N]

theorem combine {n : ℕ} {i : Site} {a b X s : ℝ} (k : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hs : s ≤ a * X)
    (hf : ∀ N : ℕ, n ≤ N → (Model.ball N).val + (Model.ball N).val < ‖i‖ →
      s ≤ b * (Orbit.weight k n * X) / ((N:ℝ)+1)^k) :
    s ≤ ((a+b)*32^k) * (Orbit.weight k n * X) / (1+‖i‖)^k := by
  have hw : 0 ≤ Orbit.weight k n := zero_le_one.trans (Orbit.weight_one ..)
  have he (j : ℕ) (hj : 1+‖i‖ ≤ 32*((j:ℝ)+1)) :
      (a+b)*(Orbit.weight k n * X) / ((j:ℝ)+1)^k ≤
        ((a+b)*32^k) * (Orbit.weight k n * X) / (1+‖i‖)^k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj k)
      (by positivity : 0 ≤ (a+b)*(Orbit.weight k n * X))).trans_eq ?_
    rw [mul_pow]
    ring
  rcases le_or_gt (1+‖i‖) (32*((n:ℝ)+1)) with hi|hi
  · refine (hs.trans ?_).trans (he n hi)
    unfold Orbit.weight
    rw [le_div_iff₀ (by positivity),mul_right_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity)
  obtain ⟨N,hN,hc,hj⟩ := aperture hi
  refine ((hf N hN hc).trans ?_).trans (he N hj)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (mul_nonneg hw hX)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
