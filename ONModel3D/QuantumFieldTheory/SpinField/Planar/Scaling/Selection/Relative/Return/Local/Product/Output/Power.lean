module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Input
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Geometry
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The remaining ordinary posterior powers cost at most a fixed
geometric factor in the finite-algebra representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Module
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap_zero)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Band (Spectrum level_mem level_range)
open Band.Path (Ready amount amount_nonneg walk walk_succ)
open Digit.Hole (ShiftedTail digit_zero digit_at_ancestor residue_digit residue_mem suffix_clearance)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "Coordinates" => StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F

private theorem ready_origin (hm : 1 ≤ m) (n : ℕ) : Ready m 2 0 n := by
  intro start t _ ht
  refine ⟨residue_mem .., suffix_clearance hm ⟨t - 2, by omega, by omega, ?_⟩⟩
  constructor
  · rw [residue_digit (by omega : t - 2 < t), ← digit_at_ancestor]
    exact digit_zero ..
  · rw [residue_digit (by omega : t - 2 + 1 < t), ← digit_at_ancestor]
    exact digit_zero ..

private theorem walk_origin (s : Setup v r) (n : ℕ) (x : Test) :
    walk s 0 n x = ((posterior s) ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ, digit_zero, ih, pow_succ', mul_apply_eq_comp]
    apply congrArg (posterior s)
    apply Series.ext
    intro d
    rw [term_linear, shiftMap_zero, one_apply_eq_self]

theorem representative_power (a : Coordinates) (M : ℕ) (V : Spectrum s T) (hs : ShiftedTail v)
    (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ D l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (x : Test),
      amount v M k p (representative a M (((posterior s) ^ n) x)) ≤
        C * amount v M l j x * ((2 : ℝ) ^ D) ^ n := by
  have hm : 1 ≤ m := by
    have hb : 2 < width m := by exact_mod_cast v.wide
    unfold width at hb
    omega
  have hT : (0 : ℝ) ≤ T := (by norm_num : (0 : ℝ) ≤ 3).trans V.cutoff
  obtain ⟨D, l, j, hj, C, hC, hb⟩ := pathInput_bound V a M hs (γ := 0) hT 2 k hp
  refine ⟨D, l, j, hj, C, hC, fun n x => ?_⟩
  have hzero : V.Above a M 0 x := fun e he i => ((level_range (level_mem i)).1.not_gt he).elim
  have hx := (le_add_of_nonneg_left (amount_nonneg k p (pathInput a M 0 n x))).trans
    (hb 0 n x (ready_origin hm n) hzero)
  rw [walk_origin] at hx
  have hpoly : (n + 1 : ℝ) ^ D ≤ ((2 : ℝ) ^ D) ^ n := by
    rw [← pow_mul, Nat.mul_comm D n, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    simpa only [one_mul, one_add_one_eq_two] using
      Real.mul_add_one_le_add_one_pow (a := 1) zero_le_one n
  refine hx.trans ?_
  rw [Band.Path.pathRate, neg_zero, Real.rpow_zero, one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_right hpoly (mul_nonneg hC (amount_nonneg l j x))).trans_eq
    (mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
