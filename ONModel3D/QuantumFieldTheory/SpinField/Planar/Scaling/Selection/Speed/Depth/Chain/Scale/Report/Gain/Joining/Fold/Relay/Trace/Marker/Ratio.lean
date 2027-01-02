module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the ratio of actual magnetic units, charging the coarse exponential bound for the weak error alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Relay.Positive (Estimate divisor)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m L j d n k : ℕ} {α C M Z θ : ℝ} {ρ : Spacing}
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A} {s t : ℕ}
    {mark : Fin 2 → A → ℝ}

theorem ratio (ha : Growth ν α C) (hd : d = ⌊ρ.val*n⌋₊)
    (hρ : ρ.val ≤ 1) (hp : 1 ≤ d) (L : ℕ) :
    leg ν (width L*d) / leg ν (width L*n) ≤ C*(2/ρ.val) := by
  have hw : d ≤ n := hd.le.trans (Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ))
  have he : ρ.val*n < (d:ℝ)+1 := by rw [hd]; exact Nat.lt_floor_add_one _
  have hz : (n:ℝ) ≤ (2/ρ.val)*d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ρ.property]
    linarith only [he,Nat.one_le_cast (α := ℝ) |>.mpr hp]
  rw [div_le_iff₀ (leg_pos ha.free _)]
  refine Expense.compare ha (Nat.mul_pos (width_pos _) hp) (Nat.mul_le_mul_left _ hw) ?_
  rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm (2/ρ.val)]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

def cap (C M Z : ℝ) (m : ℕ) := 10 + Expense.exponent C M (2*Z) m

theorem scale (ha : Growth ν α C) (hM : 0 ≤ M) (hZ : 1 ≤ Z) (hj : 1 ≤ j) (hL : 1 ≤ L)
    (hn : n ≤ width m * width m^j)
    (h : Estimate ν mark q U s (-(t:ℤ)) x k t L n θ M) :
    testNorm k (Arm.test θ k t) (divisor mark U s (-(t:ℤ)) x n) * Z ≤
      exp (Expense.exponent C M (2*Z) m * j) := by
  have hu := Expense.inverse_bound ha hM (by positivity : 0 ≤ 2*Z) hj hL h.distance hn h.lower
  refine (mul_le_mul_of_nonneg_right h.bound (zero_le_one.trans hZ)).trans ?_
  rw [mul_right_comm]
  exact (mul_inv_le_iff₀ (Real.sqrt_pos.mpr h.positive)).mpr hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
