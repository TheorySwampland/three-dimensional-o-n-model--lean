module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The measured two-point root cancels the magnetic unit at the displaced outer annulus. Only the unpredicted point needs a fixed exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Relay.Positive (cash divisor Estimate)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {m c j d L s k : ℕ} {p : Site} {x : X}
    {ν : State} {ε α H M Z R : ℝ}
    {mark : Fin 2 → A → ℝ} {q : Letters A}

local notation "t₀" => (-(j:ℤ))
local notation "r₀" => Arm.test ε k j
local notation "v₀" => divisor mark U s (-(j:ℤ)) x d

theorem raw (a : Place m c j d p) (hg : Growth ν α H)
    (hM : 1 ≤ M) (hz : 1 ≤ Z) (hL : 1 ≤ L)
    (he : Estimate ν mark q U s t₀ x k j L d ε M)
    (hr : Expense.exponent H M (2*Z) m ≤ R) :
    testNorm k r₀ v₀ * Z ≤ exp (R*j) := by
  have hj := a.initial.first.positive
  have h₀ := Real.sqrt_pos.mpr he.positive
  have hZ := zero_le_one.trans hz
  have h := Expense.inverse_bound hg (zero_le_one.trans hM)
    (show 0 ≤ 2*Z by positivity) hj hL he.distance a.upper he.lower
  refine (mul_le_mul_of_nonneg_right he.bound hZ).trans ?_
  rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ h₀]
  exact h.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))) h₀.le)

theorem scaled (a : Place m c j d p) (w : Expense.Price ν m α)
    (hM : 1 ≤ M) (he : Estimate ν mark q U s t₀ x k j L d ε M)
    (hε : α * (2*c:ℕ) = ε)
    (hA : 2*(w.C*Expense.Record.factor m 1*M) ≤ exp (ε*j)) :
    testNorm k r₀ v₀ *
      (exp (2*α*((2*c*j:ℕ):ℝ)) * leg ν (d/16*width L) / leg ν L) ≤ exp (3*ε*j) := by
  have hl := leg_pos w.growth.free L
  have h₀ := Real.sqrt_pos.mpr he.positive
  have hh := a.wide.compare w hM le_rfl he.lower
  have hp := leg_pos w.growth.free (d/16*width L)
  refine (mul_le_mul he.bound (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (exp_pos _).le) hl.le)
    (by positivity) (by positivity)).trans ?_
  have e : 2*α*((2*c*j:ℕ):ℝ) = 2*ε*j := by
    rw [Nat.cast_mul,← mul_assoc, mul_assoc (2:ℝ) α, hε]
  rw [e]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hA
    (exp_pos (2*ε*j)).le).trans_eq ?_)
  · field_simp
  rw [← Real.exp_add]
  congr 1
  ring

theorem precision {a e H : ℝ} {c j : ℕ}
    (hc : 1 ≤ c) (h : 0 ≤ H+e) (hz : 1 ≤ Z) (ha : 0 ≤ a)
    (hp : a * Z ≤ exp (H*j)) :
    a * exp (-(H+e)*((2*c*j:ℕ):ℝ)) ≤ exp (-e*j) := by
  have hs := (le_mul_of_one_le_right ha hz).trans hp
  have ht : (j:ℝ) ≤ ((2*c*j:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega))
  refine (mul_le_mul hs (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht
    (neg_nonpos.mpr h))) (exp_pos _).le (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
