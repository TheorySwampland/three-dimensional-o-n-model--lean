module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Vacuum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The integral along a positive ray stays in the closed magnetic
span. Its point readings are the ordinary integrals of the divergence,
and translating the ray advances its lower endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Bounds

open Critical Filter MeasureTheory Set
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {C t s : ℝ} (h : Bounds B F C)

theorem leg_mem (ht : 0 < t) : h.leg t ∈ B.span := by
  have hm (r : ℝ) (hr : 0 < r) := (h.property hr).1
  simp only [Reflection.span,← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal] at hm ⊢
  intro x hx
  rw [leg,ray,← Complex.coe_smul,inner_smul_right,
    ← integral_inner (ray_integrable h.continuous h.bound ht)]
  suffices (∫ r in Ioi t, ⟪x,h.vector r⟫_ℂ) = 0 from by rw [this,mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hm r (ht.trans hr) x hx

theorem leg_read (ht : 0 < t) (p : Probe) :
    ⟪h.leg t,B.vector p⟫_ℂ = 3 * ∫ r in Ioi t, divergence F r p := by
  rw [leg,ray,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.ofReal_ofNat,
    ← inner_conj_symm,← integral_inner (ray_integrable h.continuous h.bound ht),
    ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [inner_conj_symm,(h.property (ht.trans hr)).2.2]

theorem leg_time (ht : 0 < t) (hs : 0 ≤ s) : B.time s (h.leg t) = h.leg (t+s) := by
  refine Bounded.ext (v := B.vector) (B.shift_mem hs (h.leg_mem ht))
    (h.leg_mem (add_pos_of_pos_of_nonneg ht hs)) fun p => ?_
  rw [B.symmetric hs,B.shift p hs,h.leg_read ht,h.leg_read (add_pos_of_pos_of_nonneg ht hs)]
  congr 1
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : t < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr), indicator_of_mem
      (mem_Ioi.mpr (add_lt_add_left hr s)),h.advance r (ht.trans hr) s hs]
  · rw [indicator_of_notMem (show r ∉ Ioi t from hr),
      indicator_of_notMem (show r+s ∉ Ioi (t+s) by simpa using hr)]

theorem leg_pair (ht : 0 < t) (hs : 0 ≤ s) :
    ⟪h.leg t,B.time s (h.leg t)⟫_ℂ = (‖h.leg (t+s/2)‖ ^ 2 : ℝ) := by
  have hp : 0 ≤ s/2 := by positivity
  rw [h.leg_time ht hs,show t+s = t+s/2+s/2 by ring,
    ← h.leg_time (add_pos_of_pos_of_nonneg ht hp) hp,
    ← B.symmetric hp,h.leg_time ht hp,inner_self_eq_norm_sq_to_K]
  norm_cast

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Bounds
