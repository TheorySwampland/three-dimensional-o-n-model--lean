module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Density
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real parts of bounded continuous complex cylinder approximations
give real cylinder approximations with no increase in squared error.
The coordinate family need not be countable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

open MeasureTheory Scaling.Selection.Reference.Reflection
open scoped BoundedContinuousFunction InnerProductSpace

variable {I : Type*} {ρ : Measure (I → ℝ)}

private theorem integral_square (v : Lp ℂ 2 ρ) :
    (∫ ξ, ‖v ξ‖^2 ∂ρ) = ‖v‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact Complex.ofReal_injective h

theorem real_dense (ρ : Measure (I → ℝ)) [IsFiniteMeasure ρ]
    {g : (I → ℝ) → ℝ} (hg : MemLp g 2 ρ) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset I) (P : (↥s → ℝ) →ᵇ ℝ), (∫ ξ, (g ξ - P (s.restrict ξ))^2 ∂ρ) < ε := by
  let G (ξ : I → ℝ) := (g ξ : ℂ)
  have hG : MemLp G 2 ρ := hg.ofReal
  let u := hG.toLp G
  obtain ⟨v,hd,hv⟩ := (Metric.dense_iff.mp (dense_cylinders ρ)) u _ (Real.sqrt_pos.mpr he)
  obtain ⟨s,P,hP⟩ := hv
  let Q := BoundedContinuousFunction.ofNormedAddCommGroup (fun w => (P w).re)
    (Complex.continuous_re.comp P.continuous) ‖P‖
    (fun w => (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (P.norm_coe_le_norm w)))
  refine ⟨s,Q,?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
  have hb : ‖u-v‖^2 < ε := (Real.lt_sqrt (norm_nonneg _)).mp hd
  have hi : Integrable (fun ξ => ‖(u-v) ξ‖^2) ρ := ((Lp.memLp (u-v)).norm).integrable_sq
  refine lt_of_le_of_lt ?_ hb
  rw [← integral_square]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi ?_
  filter_upwards [Lp.coeFn_sub u v, hG.coeFn_toLp,hP] with ξ hξ hu hv'
  rw [hξ,Pi.sub_apply,show u ξ = G ξ from hu,hv']
  have hh := Complex.abs_re_le_norm (G ξ - P (s.restrict ξ))
  rw [Complex.sub_re,show (G ξ).re = g ξ from rfl] at hh
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hh 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior
