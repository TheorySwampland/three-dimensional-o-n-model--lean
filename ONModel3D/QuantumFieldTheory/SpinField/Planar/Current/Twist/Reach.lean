module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach.Hold

/-! Every finite transverse entrance is paid by the mass of an ordinary
bridge reaching the same set before its first visit to the field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach

open StatisticalMechanics.Susceptibility.Average
open Scaling.Thermal.Length
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (R : Rotor V E) (B : Finset V)

theorem touch_mass (n : ℕ) (x : V) {q : V → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    ENNReal.ofReal (Row.touch R B n x q) ≤ mass R B x (Rotor.extend q) := by
  induction n generalizing x q with
  | zero => simp [Row.touch]
  | succ n ih =>
    by_cases hx : x ∈ B
    · rw [Row.touch_in R n hx, on_target R B hx hq]
    rw [Row.touch_out R n hx]
    exact extend_step R B n hx hq hu (fun y _ hr hr' => ih y hr hr')

/-- The clock of the added field vertex is one, at every stage. -/
theorem touch_le (n : ℕ) (x : V) {q : V → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    Row.touch R B n x q ≤ R.Z q *
      (Weak.reach R.graph (Source.table q 1) (some x) none
        (Source.physical (fun i => i ∈ B))).toReal := by
  have he : Source.table q 1 = Rotor.extend q := by funext i; cases i <;> rfl
  have hfin := Weak.reach_finite R.graph (a := some x) (b := none)
    (A := Source.physical (fun i => i ∈ B)) (Rotor.extend_nonneg hq)
  have ht := touch_mass R B n x hq hu
  unfold mass at ht
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) ht
  rw [ENNReal.toReal_ofReal (Row.touch_nonneg R B n x hq), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (NonGaussian.Bridge.vacuum_pos _ _).le] at hr
  rw [he, mul_comm]
  exact hr

theorem hit_le (x : V) :
    Row.hit R B x ≤ R.Z 1 *
      (Weak.reach R.graph 1 (some x) none (Source.physical (fun i => i ∈ B))).toReal := by
  refine ciSup_le fun n => ?_
  simpa only [Source.table_one] using touch_le R B n x zero_le_one le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach
