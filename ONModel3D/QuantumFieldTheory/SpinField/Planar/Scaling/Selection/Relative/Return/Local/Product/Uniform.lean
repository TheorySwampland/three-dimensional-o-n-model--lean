module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Output.Iteration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import Mathlib.Tactic.Positivity

/-! The stationary constant stays fixed. Centering removes the zero
band, so a strictly positive rate bounds all remaining posterior powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Module
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Neutral (posterior_unit)
open Letter.Center (reading)
open LocalTest (regular)
open Meet.Restart.Layer (unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Band (Spectrum)
open Band.Path (amount amount_nonneg pathRate pathRate_nonneg)
open Digit.Hole (ShiftedTail)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "e₀" => (embed (unitTest v.estimates) : Test)
local notation "b" => (width m : ℝ)

theorem uniform_power
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)
    (V : Spectrum s T) (hs : ShiftedTail v) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (x : Test),
      amount v M k p (representative a M (((posterior s) ^ n) x)) ≤
        C * amount v M l j x := by
  have hm : 1 ≤ m := by
    have hb : 2 < width m := by exact_mod_cast v.wide
    unfold width at hb
    omega
  obtain ⟨δ, hδ, hδ₁, habove⟩ := Response.center_above V a M
  have hδT : δ ≤ T := hδ₁.trans ((by norm_num : (1 : ℝ) ≤ 3).trans V.cutoff)
  obtain ⟨D, l₀, j₀, hj₀, C₀, hC₀, hpath⟩ := pathInput_bound V a M hs hδT 2 k hp
  let B := ∑' t, pathRate m δ D t
  have hB : 0 ≤ B := tsum_nonneg fun _ => pathRate_nonneg ..
  have hsum : Summable (pathRate m δ D) := by
    have hb : 1 < b := one_lt_two.trans v.wide
    exact Meet.Reading.Orbit.weight_sum D (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)
      (Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hδ))
  let U (x : Test) := reading s.dynamics.Q x • e₀
  let Y (x : Test) := x - U x
  have hY (n : ℕ) (x : Test) :
      amount v M k p (representative a M (((posterior s) ^ n) (Y x))) ≤
        (B * C₀) * amount v M l₀ j₀ (Y x) := by
    have hx := (le_add_of_nonneg_left (amount_nonneg k p (pathInput a M 0 n (Y x)))).trans
      (hpath 0 n (Y x) (ready_origin hm n) (habove x))
    rw [walk_origin] at hx
    exact hx.trans ((mul_le_mul_of_nonneg_right
      (hsum.le_tsum n (fun t _ => pathRate_nonneg m δ D t))
      (mul_nonneg hC₀ (amount_nonneg l₀ j₀ (Y x)))).trans_eq (mul_assoc ..).symm)
  obtain ⟨_, l₁, j₁, _, C₁, hC₁, hpower⟩ := representative_power a M V hs k hp
  have hU (x : Test) : amount v M k p (representative a M (U x)) ≤ C₁ * amount v M l₁ j₁ (U x) := by
    simpa only [pow_zero, one_apply_eq_self, mul_one] using hpower 0 (U x)
  have hunit (n : ℕ) : ((posterior s) ^ n) e₀ = e₀ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, posterior_unit]
  have hfixed (n : ℕ) (x : Test) : ((posterior s) ^ n) (U x) = U x := by
    dsimp only [U]
    rw [map_smul, hunit]
  have hy := (center_priced s M l₀ hj₀).smul (mul_nonneg hB hC₀)
  have hu := (constant_priced s M l₁ j₁).smul hC₁
  obtain ⟨l, j, hj, C, hC, h⟩ := hy.add hu
  refine ⟨l, j, hj, C, hC, fun n x => ?_⟩
  have he : representative a M (((posterior s) ^ n) x) =
      representative a M (((posterior s) ^ n) (Y x)) + representative a M (U x) := by
    dsimp only [Y]
    rw [map_sub, hfixed, representative_sub, sub_add_cancel]
  rw [he]
  exact (amount_add v M k hp _ _).trans ((add_le_add (hY n x) (hU x)).trans (h x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
