module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Ratio
import Mathlib.Tactic

/-! Chord distance determines the radial defect of the sum of two unit
vectors. The rationalized defect has no singularity at antipodal pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open Filter
open scoped Topology

variable {N : ℕ+}

theorem norm_sum (e f : Spin N) : ‖e.val + f.val‖^2 + ‖e.val - f.val‖^2 = 4 := by
  rw [parallelogram_law_with_norm ℝ, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  norm_num

theorem defect (e f : Spin N) :
    ‖e.val + f.val‖ - 2 = -(‖e.val - f.val‖^2) / (2 + ‖e.val + f.val‖) := by
  apply (eq_div_iff (by positivity)).mpr
  linear_combination norm_sum e f

theorem kappa_defect (ρ : ℝ) (r : ℕ) (L : ℕ+) (e f : Spin N) :
    kappa ρ r L * (‖e.val + f.val‖ - 2) =
      ((-2*ρ / r) * (Real.sqrt L.val * ‖e.val - f.val‖)^2) / (2 + ‖e.val + f.val‖) := by
  rw [kappa,defect,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

variable {α : Type*} {l : Filter α} {L : α → ℕ+} {e f : α → Spin N} {u : ℝ}

theorem distance_limit (hL : Tendsto L l atTop)
    (hu : Tendsto (fun i => Real.sqrt (L i).val * ‖(e i).val - (f i).val‖) l (𝓝 u)) :
    Tendsto (fun i => ‖(e i).val - (f i).val‖) l (𝓝 0) := by
  refine (hu.div_atTop (Chart.sqrt_limit.comp hL)).congr fun i => ?_
  exact mul_div_cancel_left₀ _ (Chart.sqrt_pos (L i)).ne'

theorem norm_limit (hL : Tendsto L l atTop)
    (hu : Tendsto (fun i => Real.sqrt (L i).val * ‖(e i).val - (f i).val‖) l (𝓝 u)) :
    Tendsto (fun i => ‖(e i).val + (f i).val‖) l (𝓝 2) := by
  have h := (((distance_limit hL hu).pow 2).const_sub 4).sqrt
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,show (4:ℝ) = 2^2 by norm_num,
    Real.sqrt_sq zero_le_two] at h
  refine h.congr fun i => ?_
  have he : (2:ℝ)^2 - ‖(e i).val - (f i).val‖^2 = ‖(e i).val + (f i).val‖^2 := by
    linear_combination -norm_sum (e i) (f i)
  rw [he,Real.sqrt_sq (norm_nonneg _)]

theorem defect_limit (ρ : ℝ) (r : ℕ) (hL : Tendsto L l atTop)
    (hu : Tendsto (fun i => Real.sqrt (L i).val * ‖(e i).val - (f i).val‖) l (𝓝 u)) :
    Tendsto (fun i => kappa ρ r (L i) * (‖(e i).val + (f i).val‖ - 2)) l
      (𝓝 (-ρ*u^2/(2*r))) := by
  have h := ((hu.pow 2).const_mul (-2 * ρ / r)).div
    ((norm_limit hL hu).const_add 2) (by norm_num)
  rw [show -2 * ρ / r * u^2 / (2+2) = -ρ * u^2 / (2*r) by ring] at h
  refine h.congr fun i => ?_
  exact (kappa_defect ρ r (L i) (e i) (f i)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
