module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Strong
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Existence of the flat finite coefficient from the local contact
bound. One comparison with a curved profile suffices for its tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

def regular (g : ℝ → ℝ) (U r : ℝ) : ℝ := flat g r + π * U ^ 2 * r ^ (-2 : ℝ)

def coefficient (g : ℝ → ℝ) (U : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), regular g U r

variable {U K η : ℝ} {f g : ℝ → ℝ}

private theorem local_bound {r : ℝ} (hr : 0 < r)
    (h : |g r - U ^ 2 / r ^ 6| ≤ K * r ^ (η - 5)) :
    ‖regular g U r‖ ≤ π * K * r ^ (η - 1) := by
  have he : regular g U r = -(π * r ^ 4) * (g r - U ^ 2 / r ^ 6) := by
    rw [regular, flat, Real.rpow_neg hr.le, Real.rpow_two]
    field_simp
    ring
  have hp : r ^ 4 * r ^ (η - 5) = r ^ (η - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    norm_num
    ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * r ^ 4)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ π * r ^ 4)).trans_eq ?_
  rw [← hp]
  ring

theorem Plane.integrable_regular (h : Plane f g) (hη : 0 < η)
    (h₀ : ∀ r ∈ Ioc (0 : ℝ) 1, |g r - U ^ 2 / r ^ 6| ≤ K * r ^ (η - 5)) :
    IntegrableOn (regular g U) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun r : ℝ => r ^ (η - 1)) (Ioc 0 1) :=
      Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith only [hη]))
    have hm : Measurable (regular g U) := by
      have hg := h.right
      unfold regular flat
      fun_prop
    refine (hi.const_mul (π * K)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using local_bound hr.1 (h₀ _ hr)
  · exact (h.flat_integrable one_pos).add
      ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos).const_mul _)

theorem Plane.tendsto_planar (h : Plane f g) (hη : 0 < η)
    (h₀ : ∀ r ∈ Ioc (0 : ℝ) 1, |g r - U ^ 2 / r ^ 6| ≤ K * r ^ (η - 5)) :
    Tendsto (planar g U) (𝓝[>] 0) (𝓝 (coefficient g U)) := by
  have ht := (h.integrable_regular hη h₀).continuousWithinAt_Ici_primitive_Ioi
  refine (ht.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  dsimp only [regular, planar]
  rw [integral_add (h.flat_integrable he)
      ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) he).const_mul _),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) he,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
