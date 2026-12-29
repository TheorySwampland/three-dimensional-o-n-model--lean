module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primitive.Ray

/-! Construct the divergence against the vacuum from bounded
finite magnetic readings. Its positive-time ray is the vacuum
leg of the stress trace, with no integration through time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory Set
open scoped Topology InnerProductSpace

structure Bounds {Q : FieldLaw 2} (B : Reflection Q) (F : Entries) (C : ℝ) : Prop where
  nonnegative : 0 ≤ C
  estimate : ∀ t > (0:ℝ), Bounded B.vector (divergence F t) (C * (t^4)⁻¹)
  advance : ∀ t > (0:ℝ), ∀ s : ℝ, ∀ hs : 0 ≤ s, ∀ p : Probe,
    divergence F (t+s) p = divergence F t (p.later s hs)

namespace Bounds

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {C t s : ℝ} (h : Bounds B F C)

include h in
theorem entries (ht : 0 < t) :
    ∃ x : B.Space, x ∈ B.span ∧ ‖x‖ ≤ C * (t^4)⁻¹ ∧
      ∀ p, ⟪x,B.vector p⟫_ℂ = divergence F t p :=
  (h.estimate _ ht).exists (mul_nonneg h.nonnegative (by positivity))

def vector (t : ℝ) : B.Space := if ht : 0 < t then (h.entries ht).choose else 0

theorem property (ht : 0 < t) :
    h.vector t ∈ B.span ∧ ‖h.vector t‖ ≤ C * (t^4)⁻¹ ∧
    ∀ p, ⟪h.vector t,B.vector p⟫_ℂ = divergence F t p := by
  rw [vector,dite_eq_left ht]
  exact (h.entries ht).choose_spec

theorem bound : ∀ t > (0:ℝ), ‖h.vector t‖ ≤ C * (t^4)⁻¹ := fun _ ht => (h.property ht).2.1

theorem time (ht : 0 < t) (hs : 0 ≤ s) : B.time s (h.vector t) = h.vector (t+s) := by
  have hx := h.property ht
  have hy := h.property (add_pos_of_pos_of_nonneg ht hs)
  refine Bounded.ext (v := B.vector) (B.shift_mem hs hx.1) hy.1 ?_
  intro p
  rw [B.symmetric hs,B.shift p hs,hx.2.2,hy.2.2,h.advance t ht s hs]

theorem continuous : ContinuousOn h.vector (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hc := (B.continuous_time (h.vector (t/2))).comp (continuous_id.sub (continuous_const (y := t/2)))
  refine ContinuousAt.continuousWithinAt (hc.continuousAt.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with u hu
  change h.vector u = B.time (u-t/2) (h.vector (t/2))
  rw [h.time (half_pos ht) (sub_nonneg.mpr hu.le),add_sub_cancel]

def leg := ray h.vector

theorem leg_bound (ht : 0 < t) : ‖h.leg t‖ ≤ C * (t^3)⁻¹ :=
  ray_bound h.bound ht

theorem leg_deriv (ht : 0 < t) : HasDerivAt h.leg ((-3:ℝ) • h.vector t) t :=
  ray_hasDerivAt h.continuous h.bound ht

def amplitude := ‖h.leg (1/2)‖ ^ 2

theorem zero (hd : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0) :
    h.amplitude = 0 := by
  have hv (t) (ht : 0 < t) : h.vector t = 0 := by
    refine Bounded.ext (v := B.vector) (h.property ht).1 B.span.zero_mem ?_
    intro p
    rw [(h.property ht).2.2,hd t ht,inner_zero_left]
  have h₀ : h.leg (1/2) = 0 := by
    unfold leg ray
    rw [integral_eq_zero_of_ae,smul_zero]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hv r ((by norm_num : (0:ℝ) < 1/2).trans hr)
  rw [amplitude,h₀,norm_zero,sq,zero_mul]

end Bounds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
