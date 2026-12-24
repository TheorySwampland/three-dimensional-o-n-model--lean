module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Sandwich
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The marked kernel after the conditional covariance of the signs has been
subtracted. It is symmetric, nonnegative and at most the product of the two
heights. The height times the potential is the kernel applied to the source, so
the potential is bounded for every environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
variable {N : ℕ+} {β : ℝ} {E : Axes N} {a : Site → ℝ} {η : SpinConfiguration N} {x y : Site} {R : ℕ}
  {P Q : Finset Site} {f g : Site → ℝ}

/-- The marked kernel at zero field without the conditional covariance of the signs. -/
def excess (β : ℝ) (a : Site → ℝ) (x y : Site) : ℝ :=
  kernel β 0 a x y - a x * a y * covariance β 0 a x y

theorem excess_comm (β : ℝ) (a : Site → ℝ) (x y : Site) : excess β a x y = excess β a y x := by
  rw [excess, excess, kernel_symm, covariance_comm, mul_comm (a x)]

theorem excess_nonneg (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) : 0 ≤ excess β a x y :=
  sub_nonneg.mpr (mul_covariance_le_kernel hβ le_rfl ha x y)

theorem excess_le (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    excess β a x y ≤ height β 0 a x * height β 0 a y :=
  kernel_sub_mul_covariance_le hβ le_rfl ha x y

theorem amplitude_nonneg' (v : SpinSpace N) (η : SpinConfiguration N) (x : Site) :
    0 ≤ amplitude v η x := abs_nonneg _

theorem excess_eq_zero (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (h : height β 0 a x = 0) (y : Site) :
    excess β a x y = 0 :=
  le_antisymm ((excess_le hβ ha x y).trans_eq (by rw [h, zero_mul])) (excess_nonneg hβ ha x y)

/-- The height times the potential is the kernel applied to the source. -/
theorem height_mul_bulk (hβ : 0 ≤ β) (E : Axes N) (R : ℕ) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) (η : SpinConfiguration N) : height β 0 (amplitude E.p η) x * bulk β E R Q g x η =
      (∑ y ∈ Q, excess β (amplitude E.p η) x y * g y) / (R:ℝ) ^ 2 := by
  change _ * ((∑ y ∈ Q, excess β (amplitude E.p η) x y * g y) / _) = _
  by_cases h : height β 0 (amplitude E.p η) x = 0
  · rw [h, zero_mul, Finset.sum_eq_zero fun y _ => by
      rw [excess_eq_zero hβ (amplitude_nonneg' _ _) h, zero_mul], zero_div]
  · field_simp

theorem height_mem (hβ : 0 ≤ β) (E : Axes N) (η : SpinConfiguration N) (x : Site) :
    height β 0 (amplitude E.p η) x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x, height_le_one β 0 ⟨E.p, mem_sphere_zero_iff_norm.mpr E.norm_p⟩ η x⟩

/-- The potential is bounded for every environment. -/
theorem abs_bulk_le (hβ : 0 ≤ β) (E : Axes N) (R : ℕ) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) (η : SpinConfiguration N) :
    |bulk β E R Q g x η| ≤ (∑ y ∈ Q, |g y|) / (R:ℝ) ^ 2 := by
  have h0 : 0 ≤ (∑ y ∈ Q, |g y|) / (R:ℝ) ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  have hx := height_mem hβ E η x
  rcases hx.1.eq_or_lt with h | h
  · have : bulk β E R Q g x η = 0 := by
      change _ / ((R:ℝ) ^ 2 * height β 0 (amplitude E.p η) x) = 0
      rw [← h, mul_zero, div_zero]
    rwa [this, abs_zero]
  · refine le_of_mul_le_mul_left ?_ h
    rw [← abs_of_pos h, ← abs_mul, height_mul_bulk hβ, abs_div, abs_of_nonneg (sq_nonneg (R:ℝ)),
      abs_of_pos h, mul_div_assoc']
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_mul, abs_of_nonneg (excess_nonneg hβ (amplitude_nonneg' _ _) x y)]
    refine mul_le_mul_of_nonneg_right ((excess_le hβ (amplitude_nonneg' _ _) x y).trans ?_)
      (abs_nonneg _)
    exact mul_le_of_le_one_right h.le (height_mem hβ E η y).2

/-- The kernel is symmetric, so two finite sources may be exchanged. -/
theorem exchange (hβ : 0 ≤ β) (E : Axes N) (R : ℕ) (P Q : Finset Site) (f g : Site → ℝ)
    (η : SpinConfiguration N) :
    ∑ x ∈ P, f x * (height β 0 (amplitude E.p η) x * bulk β E R Q g x η) =
      ∑ y ∈ Q, g y * (height β 0 (amplitude E.p η) y * bulk β E R P f y η) := by
  simp only [height_mul_bulk hβ, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_)
  rw [excess_comm]
  ring

theorem bulk_cover (β : ℝ) (E : Axes N) (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : bulk β E R Q g x (cover E η) = bulk β E R Q g x η := by
  rw [bulk, bulk, amplitude_p_cover]

/-- The potential is linear in the source. -/
theorem bulk_combine (β : ℝ) (E : Axes N) (R : ℕ) (Q : Finset Site) (f g : Site → ℝ) (r s : ℝ)
    (x : Site) (η : SpinConfiguration N) : bulk β E R Q (fun y => r * f y + s * g y) x η =
      r * bulk β E R Q f x η + s * bulk β E R Q g x η := by
  simp only [bulk, potential, mul_div_assoc']
  rw [← add_div]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
