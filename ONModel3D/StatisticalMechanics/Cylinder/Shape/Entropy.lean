module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Bias
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Standard
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Result
import Mathlib.Tactic

/-! The low field changes the logarithmic weight by o(L), so the mean squared radius still tends to its ordered value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}
open Real
open PhaseDiagram (torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (continuous_total)
open Cylinder.Typical (moment)

theorem source_bound (L : ℕ+) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r]
    {t : ℝ} (ht : 0 < t) (σ : Periodic.T (r * L.val) L → Spin N) :
    |field L ρ m t * total 0 σ| ≤ drive ρ m r * L.val * t := by
  have h₀ : |torusMean σ 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (Cylinder.Typical.mean_bound σ)
  rw [total_eq, ← mul_assoc, abs_mul, abs_of_nonneg
    (mul_nonneg (field_pos L hρ hm ht).le (Nat.cast_nonneg _))]
  refine (mul_le_of_le_one_right
    (mul_nonneg (field_pos L hρ hm ht).le (Nat.cast_nonneg _)) h₀).trans_eq ?_
  rw [field_eq, mul_right_comm, scale_card]

theorem compare_moment (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r]
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    s * (∫ σ, ‖torusMean σ‖^2 ∂ensemble N L β ρ m r t) ≤
      s * moment N β (prismMap (r * L.val) L.val) s + 2 * (drive ρ m r * L.val * t) := by
  let q := prismMap (r * L.val) L.val
  have h := PhaseDiagram.Quenched.integral_tilted_le_logTilt_add_two_mul
    (PhaseDiagram.torusLaw N β q).toMeasure ((continuous_total 0 _).const_mul (field L ρ m t))
    (Cylinder.Typical.continuous_source s) (source_bound L hρ hm r ht)
  unfold Cylinder.Typical.source at h
  rw [integral_const_mul] at h
  exact h.trans (add_le_add_left (Cylinder.Typical.variational N β q s) _)

theorem moment_sandwich (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (r : ℕ) [NeZero r] {t : ℝ} (ht : 0 < t) :
    let q := prismMap (r * L.val) L.val
    let s := (L.val:ℝ) * √t
    let w := 2 * drive ρ m r * √t
    moment N β q (-s) - w ≤ (∫ σ, ‖torusMean σ‖^2 ∂ensemble N L β ρ m r t) ∧
    (∫ σ, ‖torusMean σ‖^2 ∂ensemble N L β ρ m r t) ≤ moment N β q s + w := by
  intro q s w
  have hp : 0 < s := mul_pos (width_pos L) (Real.sqrt_pos.mpr ht)
  have he : s*w = 2 * (drive ρ m r * L.val * t) := by
    dsimp only [s,w]
    linear_combination 2 * drive ρ m r * L.val * Real.sq_sqrt ht.le
  constructor
  · apply le_of_mul_le_mul_left _ hp
    unfold q
    linarith only [he,compare_moment N L β hρ hm r ht (-s)]
  apply le_of_mul_le_mul_left _ hp
  unfold q
  linarith only [he,compare_moment N L β hρ hm r ht s]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
