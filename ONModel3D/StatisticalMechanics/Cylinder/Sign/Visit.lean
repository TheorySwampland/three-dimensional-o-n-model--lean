module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Cone
import Mathlib.Tactic

/-! The positive midpoint inequalities are preserved by one path visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Function

variable [DecidableEq I] {x y z : I → ℝ} {f : (I → ℝ) → ℝ}

/-- One partial depletion of the amplitude at a site. -/
def visit (i : I) (t : ℝ) (x : I → ℝ) := update x i (t * x i)

theorem visit_nonneg (i : I) {t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ visit i t x := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [visit] using mul_nonneg ht (hx i)
  simpa [visit, hj] using hx j

theorem visit_mono (i : I) {t : ℝ} (ht : 0 ≤ t) (hxy : x ≤ y) :
    visit i t x ≤ visit i t y := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [visit] using mul_le_mul_of_nonneg_left (hxy i) ht
  simpa [visit, hj] using hxy j

theorem visit_le (i : I) {t : ℝ} (ht : t ≤ 1) (hx : 0 ≤ x) :
    visit i t x ≤ x := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [visit] using mul_le_of_le_one_left (hx i) ht
  simp [visit, hj]

theorem Middle.visit (h : Middle x y z) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    Middle (visit i t x) (visit i t y) (visit i t z) := by
  refine ⟨visit_nonneg i ht h.left, visit_nonneg i ht h.mid, visit_nonneg i ht h.right, ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Sign.visit, update_self, mul_pow, h.sq]
    ring
  simp [Sign.visit, hj, h.sq]

theorem Cone.visit_mul (hf : Cone f) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    Cone (fun x => x i ^ 2 * f (visit i t x)) := by
  refine ⟨(continuous_apply i |>.pow 2).mul (hf.continuous.comp
    (continuous_id.update i (continuous_const.mul (continuous_apply i)))), ?_, ?_, ?_⟩
  · intro x hx
    exact mul_nonneg (sq_nonneg _) (hf.nonneg (visit_nonneg i ht hx))
  · intro x y hx hy
    exact mul_le_mul (pow_le_pow_left₀ (hx i) (hy i) 2)
      (hf.mono (visit_nonneg i ht hx) (visit_mono i ht hy))
      (hf.nonneg (visit_nonneg i ht hx)) (sq_nonneg _)
  intro x y z h u v hu hv
  have hh := hf.middle (h.visit i ht) (u * x i) (v * z i)
    (mul_nonneg hu (h.left i)) (mul_nonneg hv (h.right i))
  rw [h.sq i]
  linarith

theorem sweep_visit (i : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    Wick.sweep i f x = ∫ t in (0:ℝ)..1, x i ^ 2 * f (visit i t x) := by
  have h := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun t => f (update x i t)) (x i)
  rw [zero_mul, one_mul] at h
  rw [Wick.sweep, ← h, intervalIntegral.integral_const_mul, sq, mul_assoc]
  rfl

theorem continuous_visit (hf : Continuous f) (i : I) (x : I → ℝ) :
    Continuous fun t => x i ^ 2 * f (visit i t x) :=
  continuous_const.mul (hf.comp (continuous_const.update i (continuous_id.mul continuous_const)))

theorem Cone.sweep (hf : Cone f) (i : I) : Cone (Wick.sweep i f) := by
  refine ⟨Wick.continuous_sweep i hf.continuous, ?_, ?_, ?_⟩
  · intro x hx
    rw [sweep_visit]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ ht => (hf.visit_mul i ht.1).nonneg hx
  · intro x y hx hy
    rw [sweep_visit, sweep_visit]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_visit hf.continuous i x).intervalIntegrable _ _)
      ((continuous_visit hf.continuous i y).intervalIntegrable _ _)
      fun _ ht => (hf.visit_mul i ht.1).mono hx hy
  intro x y z h
  rw [sweep_visit, sweep_visit, sweep_visit]
  exact Triple.interval (continuous_visit hf.continuous i x) (continuous_visit hf.continuous i y)
    (continuous_visit hf.continuous i z) fun _ ht => (hf.visit_mul i ht.1).middle h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
