module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! Recover the full norm of a signed cylinder reading from the
operator norms of its finite marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Filter Reference Meet Meet.Reading Finset
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]

abbrev Dual (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] :=
  Space A →L[ℝ] ℝ

def block (d : Dual A) (n : ℕ) :=
  d.comp (Correction.expand (tests A) (cubes.box n))

theorem block_apply (d : Dual A) (n : ℕ) (f : (↥(cubes.box n) → A) → ℝ) :
    block d n f = d ((tests A).expand (cubes.box n) f) := by
  rw [block,ContinuousLinearMap.comp_apply,Correction.expand_apply]

theorem restrict_norm (n : ℕ) (f : Space A) : ‖restrict n f‖ ≤ ‖read f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => (read f).norm_coe_le_norm _

theorem block_bound (d : Dual A) (n : ℕ) (f : Space A) :
    ‖d (finite n f)‖ ≤ ‖block d n‖ * ‖read f‖ := by
  rw [finite,← block_apply]
  exact (block d n).le_opNorm_of_le (restrict_norm n f)

theorem difference (n : ℕ) (f : Space A) :
    finite (n+1) f - finite n f = finite (n+1) (f - finite n f) := by
  apply injective
  rw [map_sub,read_finite,read_finite,read_finite,map_sub,read_finite]
  ext z
  simp only [ContinuousMap.sub_apply,crop_apply,fill_restrict (cubes.increase (Nat.le_succ n))]

def portion (d : Dual A) (n : ℕ) := ‖block d (n+1)‖ / weight n

theorem portion_nonneg (d : Dual A) (n : ℕ) : 0 ≤ portion d n :=
  div_nonneg (norm_nonneg _) (weight_pos _).le

theorem increment_bound (d : Dual A) (n : ℕ) (f : Space A) :
    ‖d (finite (n+1) f) - d (finite n f)‖ ≤ portion d n * ‖f‖ := by
  rw [← map_sub,difference,portion,div_mul_eq_mul_div,mul_div_assoc]
  exact (block_bound d (n+1) _).trans (mul_le_mul_of_nonneg_left (tail n f) (norm_nonneg _))

theorem norm_bound {d : Dual A} (h : Summable (portion d)) :
    ‖d‖ ≤ ‖block d 0‖ + ∑' n, portion d n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (tsum_nonneg (portion_nonneg d)))
  intro f
  obtain ⟨N,hN⟩ := (eventually_finite f).exists
  have he : d f = d (finite 0 f) +
      ∑ n ∈ range N, (d (finite (n+1) f) - d (finite n f)) := by
    rw [sum_range_sub (fun n => d (finite n f)),hN,add_sub_cancel]
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((block_bound d 0 f).trans (mul_le_mul_of_nonneg_left (norm_read f) (norm_nonneg _))) ?_)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.sum_le_tsum (range N) (fun n _ => portion_nonneg d n)) (norm_nonneg _)))
  rw [sum_mul]
  exact sum_le_sum fun n _ => increment_bound d n f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
