module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Blend
import Mathlib.Tactic

/-! A contraction of the transverse ball leaves its uniform density
bounded by the inverse Jacobian. We use squared factors between one
half and one for the two contractions in oneaxis/branch.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

variable {u : ℝ}

theorem root_bounds (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    1 / 2 ≤ Real.sqrt u ∧ Real.sqrt u < 1 := by
  have h := Real.sq_sqrt (by linarith [hu.1] : 0 ≤ u)
  constructor <;> nlinarith only [h, Real.sqrt_nonneg u, hu.1, hu.2]

theorem root_pos (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) : 0 < Real.sqrt u :=
  lt_of_lt_of_le (by norm_num) (root_bounds hu).1

/-- Contract by the square root of the remaining transverse squared fraction. -/
def contract (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (z : Disc a b) : Disc a b :=
  ⟨Real.sqrt u • z.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (disc_norm_le z)).trans
      (root_bounds hu).2.le⟩

theorem continuous_contract (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Continuous (contract (a := a) (b := b) hu) :=
  ((continuous_subtypeVal (p := fun z : Transverse a b => z ∈ Metric.closedBall 0 1)).const_smul
    (Real.sqrt u)).subtype_mk _

theorem discRadius_contract (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (z : Disc a b) :
    0 < discRadius (contract hu z) := by
  apply discRadius_pos
  change ‖Real.sqrt u • z.val‖ < 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (disc_norm_le z)).trans_lt (root_bounds hu).2

theorem discRadius_sq_contract (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (z : Disc a b) :
    discRadius (contract hu z) ^ 2 = 1 - u * ‖z.val‖ ^ 2 := by
  rw [discRadius_sq, contract, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by linarith [hu.1] : 0 ≤ u)]

private theorem scaling_bound (a b : Fin N) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    |((Real.sqrt u) ^ Module.finrank ℝ (Transverse a b))⁻¹| ≤ 2 ^ (N : ℕ) := by
  have hcard : Module.finrank ℝ (Transverse a b) ≤ (N : ℕ) := by
    rw [finrank_euclideanSpace]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hr : (Real.sqrt u)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (root_pos hu)]
    linarith only [(root_bounds hu).1]
  rw [← inv_pow, abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) hr _).trans
    (pow_le_pow_right₀ (by norm_num) hcard)

theorem map_contract_le (a b : Fin N) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (discLaw a b).map (contract hu) ≤ ENNReal.ofReal ((2 : ℝ) ^ (N : ℕ)) • discLaw a b := by
  refine Measure.le_iff.mpr fun S hS => ?_
  let F (x : Transverse a b) := Real.sqrt u • x
  have hF : Measurable F := by unfold F; fun_prop
  have hm : MeasurableSet (Subtype.val '' S) :=
    (MeasurableEmbedding.subtypeVal measurableSet_closedBall).measurableSet_image.mpr hS
  have hs : Subtype.val '' (contract hu ⁻¹' S) ⊆ F ⁻¹' (Subtype.val '' S) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨contract hu x, hx, rfl⟩
  rw [Measure.map_apply (continuous_contract hu).measurable hS, discLaw,
    smul_apply, smul_apply, smul_apply, discVolume,
    comap_subtypeVal_apply measurableSet_closedBall, comap_subtypeVal_apply measurableSet_closedBall]
  simp only [smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal _)]
  refine mul_le_mul_right (measure_mono hs |>.trans ?_) _
  rw [← Measure.map_apply hF hm, show F = (Real.sqrt u • ·) from rfl,
    Measure.map_addHaar_smul volume (root_pos hu).ne', smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (scaling_bound a b hu)) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
