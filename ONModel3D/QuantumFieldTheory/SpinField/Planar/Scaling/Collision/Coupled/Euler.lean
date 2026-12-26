module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Iterate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Euler

/-! Subdividing the signed dose also subdivides its magnitude. One
ensemble therefore realizes both Euler transfers with the same cost
and the same vanishing error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter Collision.Evolution
open Collision.Ring (Stack)
open scoped Topology

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ α γ : ℝ} {e : Bool} {k : ℕ}

private theorem time_div (p : Bool) (T : ℝ) (n : ℕ) : time p (T / n) = time p T / n := by
  cases p <;> simp [time, abs_div]

theorem euler (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hr : Rates ν z Δ b e k α γ)
    (Q : Budget ν z Δ) (A : Band) (d : ℕ) (v : ℝ × ℝ) (T : ℝ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ S : Stack, Fits Q A S → Q.M * |T| + S.total Q.M ≤ Q.T →
      ∃ D : Ensemble, Result Q A S D e k d v
        (fun p => Terminal.Matrix.euler (xRate e α) (yRate e α) (time p T) v n)
        (err n) (Q.M * |T|) := by
  refine ⟨_, error_limit T (cost Q A (k+k+2+d)) v, ?_⟩
  filter_upwards [steps (T := T) Q.capacity.1] with n hn S hs hT
  rw [← hn.2.2] at hT ⊢
  simpa only [time_div, advance, Terminal.Matrix.euler] using
    evolve hs h hu hb hr d n v (sq_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn.1))) hn.2.1 hT

theorem tendsto_euler (hr : Rates ν z Δ b e k α γ) (T : ℝ) (v : ℝ × ℝ) (p : Bool) :
    Tendsto (fun n => Terminal.Matrix.euler (xRate e α) (yRate e α) (time p T) v n) atTop
      (𝓝 (Terminal.Matrix.flow (xRate e α) (yRate e α) (time p T) v)) := by
  have hx : 0 ≤ xRate e α := by cases e <;> simp [xRate, hr.nonneg]
  have hy : 0 ≤ yRate e α := by cases e <;> simp [yRate, hr.nonneg]
  exact Terminal.Matrix.tendsto_euler hx hy (time p T) v

theorem size_euler_le (hr : Rates ν z Δ b e k α γ) (T : ℝ) (v : ℝ × ℝ) (p : Bool) (n : ℕ) :
    size (Terminal.Matrix.euler (xRate e α) (yRate e α) (time p T) v n) ≤
      Real.exp (2 * |T|) * size v := by
  refine (iterate_size hr.nonneg hr.upper e (time p T / n) v n).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (size_nonneg v))
  rw [abs_div, time_abs, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  by_cases hn : n = 0
  · simp [hn]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
