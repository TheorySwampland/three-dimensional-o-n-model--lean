module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Envelope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A two-sided quadratic remainder estimate gives a differentiable function
with a Lipschitz gradient. We allow the Lipschitz constant for the sup norm to
depend on dimension. The Euclidean curvature bounds are kept separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Filter Topology Asymptotics

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {K : Set (ι → ℝ)} {U : (ι → ℝ) → (ι → ℝ) → ℝ} {A B : ℝ}
  {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)}

theorem dot_self_nonneg (v : E) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_self_le (v : E) : dotProduct v v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  calc
    _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : |v i| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i
      rw [← sq]
      exact (sq_le_sq.mpr (h.trans (le_abs_self _)))
    _ = _ := by simp

/-- Semiconvexity and the upper second difference estimate combine into a bound
on the error of linear approximation by the maximizing slope. -/
theorem Envelope.remainder (h : Envelope K U A f g) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ y ∈ K, ∀ z v, U y (z + v) + U y (z - v) ≤ 2 * U y z + B * dotProduct v v)
    (x v : E) : |f (x + v) - f x - dotProduct (g x) v| ≤
      ((A + B) * Fintype.card ι) * ‖v‖ ^ 2 := by
  have h1 := h.lower x (-v)
  rw [dotProduct_neg, neg_dotProduct_neg, ← sub_eq_add_neg x v] at h1
  have h2 := mul_nonneg hA (dot_self_nonneg v)
  have h3 := mul_nonneg hB (dot_self_nonneg v)
  calc
    _ ≤ (A + B) * dotProduct v v := by
      rw [abs_le]
      constructor
      · linarith only [h.lower x v, h2, h3]
      · linarith only [h.second hu x v, h1, h2]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (dot_self_le v) (by positivity)

variable {C : ℝ}
  (h : ∀ x v, |f (x + v) - f x - dotProduct (g x) v| ≤ C * ‖v‖ ^ 2)
include h

theorem hasFDerivAt_of_remainder (x : E) : HasFDerivAt f (dotProductCLM (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have hc : Tendsto (fun v : E => C * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := E) (x := 𝓝 0)).norm.const_mul C
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with v hv
  rw [Real.norm_eq_abs, dotProductCLM_apply]
  refine (h x v).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)

/-- Compare the three increments from `y` to `x`, from `x` to `x + v` and
from `y` to `x + v`. -/
theorem gradient_increment (x y v : E) :
    dotProduct (g x - g y) v ≤ C * (‖x - y‖ ^ 2 + ‖v‖ ^ 2 + ‖x - y + v‖ ^ 2) := by
  have h1 := (abs_le.mp (h y (x - y))).1
  have h2 := (abs_le.mp (h x v)).1
  have h3 := (abs_le.mp (h y (x - y + v))).2
  rw [show y + (x - y) = x by abel] at h1
  rw [show y + (x - y + v) = x + v by abel, dotProduct_add] at h3
  rw [sub_dotProduct]
  linarith only [h1, h2, h3]

theorem lipschitz_of_remainder (hC : 0 ≤ C) : ∃ L, LipschitzWith L g := by
  classical
  have h1 (x y : E) (i : ι) : g x i - g y i ≤ 6 * C * ‖x - y‖ := by
    by_cases he : x = y
    · simp [he]
    let v : E := Pi.single i ‖x - y‖
    have hv : ‖v‖ = ‖x - y‖ := by rw [Pi.norm_single, Real.norm_eq_abs, abs_norm]
    have h2 : ‖x - y + v‖ ≤ 2 * ‖x - y‖ := by linarith [norm_add_le (x - y) v]
    have h3 := gradient_increment h x y v
    rw [hv, dotProduct_single, Pi.sub_apply] at h3
    refine le_of_mul_le_mul_right ?_ (norm_sub_pos_iff.mpr he)
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hC
    linarith only [h4]
  refine ⟨⟨6 * C, by positivity⟩, lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_⟩
  change ‖g x - g y‖ ≤ 6 * C * ‖x - y‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h2 := h1 y x i
  rw [norm_sub_rev y x] at h2
  exact ⟨by linarith, h1 x y i⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
