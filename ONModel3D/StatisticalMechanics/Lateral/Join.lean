module

public import ONModel3D.StatisticalMechanics.Prism.Spin
public import ONModel3D.StatisticalMechanics.Prism.Edge
public import ONModel3D.StatisticalMechanics.Prism.Convex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Joining two free prisms across a single link and bounding the denominator
in ising-ii/center.md, lines 3–7 and ising-ii/lateral.md, lines 18–24. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism

variable (N : ℕ+) (B : Finset Site) {β : ℝ}

theorem spin_join (hβ : 0 ≤ β) (j m : ℕ) :
    |(spin N B hβ).pressure (j+1+m) - (spin N B hβ).pressure j -
      (spin N B hβ).pressure m| ≤ β * B.card := by
  let A := spin N B hβ
  let W (n : ℕ) := A.b * A.state n
  let H (z : Pattern N B × Pattern N B) := W j z.1 * W m z.2
  have hp (n : ℕ) (x : Pattern N B) : 0 < W n x :=
    mul_pos (A.b_pos x) (A.state_pos n x)
  have hH (z) : 0 ≤ H z := (mul_pos (hp j z.1) (hp m z.2)).le
  have hI (s : ℝ) : Integrable (fun z => Real.exp s * H z) (A.ρ.prod A.ρ) :=
    (((W j).continuous.comp continuous_fst).mul ((W m).continuous.comp continuous_snd)
      |>.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hJ : Integrable (A.density j m) (A.ρ.prod A.ρ) :=
    (A.density j m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd (z) : A.density j m z = kernel N B β z.1 z.2 * H z := by
    change A.state j z.1 * (A.b z.1 * kernel N B β z.1 z.2 * A.b z.2 * A.state m z.2) =
      kernel N B β z.1 z.2 * (A.b z.1 * A.state j z.1 * (A.b z.2 * A.state m z.2))
    ac_rfl
  have he (n : ℕ) : Real.exp (A.pressure n) = A.partition n := Real.exp_log (A.partition_pos n)
  have hw (s : ℝ) : Real.exp (s + A.pressure j + A.pressure m) =
      ∫ z, Real.exp s * H z ∂A.ρ.prod A.ρ := by
    rw [Real.exp_add, Real.exp_add, he, he, mul_assoc, integral_const_mul]
    unfold H
    rw [integral_prod_mul (W j) (W m)]
    rfl
  have hl : -(β * B.card) + A.pressure j + A.pressure m ≤ A.pressure (j+1+m) := by
    rw [← Real.exp_le_exp, hw, he, ← A.integral_density]
    refine integral_mono (hI _) hJ fun z => ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_right (kernel_bounds hβ z.1 z.2).1 (hH z)
  have hu : A.pressure (j+1+m) ≤ β * B.card + A.pressure j + A.pressure m := by
    rw [← Real.exp_le_exp, hw, he, ← A.integral_density]
    refine integral_mono hJ (hI _) fun z => ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_right (kernel_bounds hβ z.1 z.2).2 (hH z)
  change |A.pressure (j+1+m) - A.pressure j - A.pressure m| ≤ β * B.card
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem spin_pressure_lower (hβ : 0 ≤ β) (n k : ℕ) :
    (spin N B hβ).pressure 0 + n * slope (spin N B hβ).pressure k - 2 * β * B.card ≤
      (spin N B hβ).pressure n := by
  have hm := (spin N B hβ).monotone_slope
  have hl := (abs_le.mp (spin_join N B hβ k 0)).1
  have hu := (abs_le.mp (spin_join N B hβ k n)).2
  have hs := (mul_le_mul_of_nonneg_left (hm (Nat.le_succ k)) (Nat.cast_nonneg (α := ℝ) n)).trans
    (secant_bounds hm (k+1) n).1
  rw [Nat.add_zero] at hl
  linarith only [hl, hu, hs]

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
