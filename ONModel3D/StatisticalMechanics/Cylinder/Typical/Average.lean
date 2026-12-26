module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Amplify
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Definition
import Mathlib.Tactic

/-! The uniform test on a finite set. Its spatial translates have the same absolute first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram
open PhaseDiagram.Periodic (blockMean)

namespace Sample

variable {N : ℕ+} {T : Type} [AddCommGroup T] {B : Finset T}

def diff (c : Fin N) (u i : T) (σ : PeriodicConfig N T) :=
  (σ i).val c - (σ (i+u)).val c

theorem continuous_diff (c : Fin N) (u i : T) : Continuous (diff c u i) := by
  unfold diff
  fun_prop

variable [Fintype T]

theorem slide_eq (c : Fin N) (u : T) (w : T → ℝ) (a : T) (σ : PeriodicConfig N T) :
    test (diff c u) (slide w a) σ = test (diff c u) w (torusShift a σ) := by
  rw [test, ← Equiv.sum_comp (Equiv.addLeft a), test]
  simp only [Equiv.coe_addLeft, slide, add_sub_cancel_left, diff, torusShift, add_assoc]

theorem stationary_test {ρ : ProbabilityMeasure (PeriodicConfig N T)} (h : StationaryPeriod ρ)
    (c : Fin N) (u : T) (w : T → ℝ) (a : T) :
    (∫ σ, |test (diff c u) (slide w a) σ| ∂ρ.toMeasure) =
      ∫ σ, |test (diff c u) w σ| ∂ρ.toMeasure := by
  simp only [slide_eq]
  exact h.integral_shift a (continuous_test (continuous_diff c u) w).abs

variable [DecidableEq T]

def uniform (B : Finset T) (i : T) := if i ∈ B then (B.card : ℝ)⁻¹ else 0

omit [AddCommGroup T] [Fintype T] in
theorem uniform_nonneg (B : Finset T) (i : T) : 0 ≤ uniform B i := by
  unfold uniform
  split <;> positivity

omit [AddCommGroup T] in
theorem uniform_sum (hB : B.Nonempty) : ∑ i, uniform B i = 1 := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  simp only [uniform, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hb.ne'

omit [AddCommGroup T] in
theorem uniform_sq (hB : B.Nonempty) : ∑ i, uniform B i ^ 2 = (B.card : ℝ)⁻¹ := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  simp only [uniform, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul]
  field_simp

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem block_coord (B : Finset T) (c : Fin N) (σ : PeriodicConfig N T) :
    blockMean B σ c = (B.card : ℝ)⁻¹ * ∑ i ∈ B, (σ i).val c := by
  rw [blockMean, PiLp.smul_apply, smul_eq_mul]
  exact congrArg ((B.card : ℝ)⁻¹ * ·) (map_sum
    (EuclideanSpace.proj c : SpinSpace N →L[ℝ] ℝ) (fun i => (σ i).val) B)

theorem uniform_eq (c : Fin N) (u : T) (B : Finset T) (σ : PeriodicConfig N T) :
    test (diff c u) (uniform B) σ = blockMean B σ c - blockMean B (torusShift u σ) c := by
  simp only [test, diff, uniform, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← mul_sum, sum_sub_distrib, block_coord, torusShift, mul_sub, add_comm u]

end Sample


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
