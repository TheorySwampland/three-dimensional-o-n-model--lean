module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach.Step

/-! A stay at a physical vertex leaves the field clock unchanged.
Consequently the continuous real row integral can be compared inside
the bridge holding integral at every remaining radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach

open StatisticalMechanics.Susceptibility.Average
open NonGaussian NonGaussian.Bridge
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (R : Rotor V E) (B : Finset V) {q : V → ℝ}

omit [Fintype V] in
private theorem lift_hold (x : V) (F : Transfer.Reading V) (hq : 0 ≤ q)
    (hn : ∀ r : V → ℝ, 0 ≤ r → 0 ≤ F r) :
    hold (some x) (fun u => ENNReal.ofReal (F (u 0 ∘ some))) (initial (Rotor.extend q)) =
      ENNReal.ofReal (Transfer.hold x F q) := by
  let G := fun r : Option V → ℝ => F (r ∘ some)
  have hc : Continuous G := F.continuous.comp (continuous_pi fun i => continuous_apply (some i))
  have ht := hold_real (some x) hc (initial (Rotor.extend q)) (Rotor.extend_nonneg hq)
    (fun r hr _ => hn (r ∘ some) fun i => hr (some i))
  change _ = ENNReal.ofReal (∫ t in (0:ℝ)..q x, G (Function.update (Rotor.extend q) (some x) t)) at ht
  simp_rw [← Rotor.extend_update] at ht
  exact ht

theorem hold_le (n : ℕ) (x y : V) (hq : 0 ≤ q) (hu : q ≤ 1)
    (ih : ∀ r, 0 ≤ r → r ≤ 1 →
      ENNReal.ofReal (Row.touch R B n y r) ≤ mass R B y (Rotor.extend r)) :
    ENNReal.ofReal (Transfer.hold x (Row.touch R B n y) q) ≤
      hold (some x) (fun t => mass R B y (t 0)) (initial (Rotor.extend q)) := by
  rw [← lift_hold x _ hq (fun _ hr => Row.touch_nonneg R B n y hr)]
  refine hold_mono _ _ fun t ht => ?_
  simp only [record_zero, initial, ← Rotor.extend_update]
  exact ih _ (Sector.update_nonneg hq x ht.1.le) ((Sector.update_le q x ht.2.le).trans hu)

/-- Pass from individual continuations to the whole real transfer row. -/
theorem extend_step (n : ℕ) {x : V} (hx : x ∉ B) (hq : 0 ≤ q) (hu : q ≤ 1)
    (ih : ∀ y r, 0 ≤ r → r ≤ 1 →
      ENNReal.ofReal (Row.touch R B n y r) ≤ mass R B y (Rotor.extend r)) :
    ENNReal.ofReal (Transfer.step R.base (Row.touch R B n) x q) ≤ mass R B x (Rotor.extend q) := by
  have hn (y : V) : 0 ≤ Transfer.hold x (Row.touch R B n y) q :=
    Transfer.hold_nonneg _ _ hq fun _ hr _ => Row.touch_nonneg R B n y hr
  rw [Transfer.step_eval, ENNReal.ofReal_sum_of_nonneg
    (fun y _ => mul_nonneg (R.base.jump_nonneg x y) (hn y))]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (step_le R B hx _)
  rw [ENNReal.ofReal_mul (R.base.jump_nonneg _ _)]
  exact mul_le_mul_right (hold_le R B n x y hq hu (ih y)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Reach
