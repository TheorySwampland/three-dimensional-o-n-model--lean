module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Probe

/-! # The tangential trace below degree one

The singularity on the two-dimensional plane is locally integrable
for `q < 1`. The trace of an odd coefficient then vanishes without
any contribution at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Chart

variable {a : Space} {q r : ℝ} {g : Space → ℝ} (c : Chart a)

theorem tangent_le (t : ℝ) (z : Plane) : ‖z‖ ≤ ‖c.pt t z‖ := by
  nlinarith [c.norm_sq t z, sq_nonneg t, norm_nonneg (c.pt t z)]

theorem ne_of_tangent (t : ℝ) {z : Plane} (hz : z ≠ 0) : c.pt t z ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le (c.tangent_le t z))

theorem cont_zero (h : Growth q g) (hr : 0 < r) (hq : q < 1) :
    ContinuousAt (fun t => probe r (c.row g t)) 0 := by
  obtain ⟨B,hB,hb⟩ := h.bound
  have hi : Integrable (fun z : Plane => heat r z + ‖z‖ ^ (-2*q) * heat r z) :=
    (heat_integrable (by decide) hr).add (radial_integrable (by decide) hr (by push_cast; linarith))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => B * (heat r z + ‖z‖ ^ (-2*q) * heat r z)) ?_ ?_ (hi.const_mul _) ?_
  · refine .of_forall fun t => ?_
    have ht : Continuous (c.pt t) := c.cont.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_heat r).measurable.mul
      (h.measurable.comp ht.measurable)).aestronglyMeasurable
  · refine .of_forall fun t => ?_
    filter_upwards [volume.ae_ne (0 : Plane)] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos _ _)]
    have he : ‖c.pt t z‖ ^ (-2*q) ≤ ‖z‖ ^ (-2*q) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (c.tangent_le t z)
        (by linarith [h.nonneg])
    calc
      _ ≤ heat r z * (B * (1 + ‖c.pt t z‖ ^ (-2*q))) :=
        mul_le_mul_of_nonneg_left (hb _ (c.ne_of_tangent t hz)) (heat_pos _ _).le
      _ ≤ heat r z * (B * (1 + ‖z‖ ^ (-2*q))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add_right he 1) hB.le) (heat_pos _ _).le
      _ = _ := by ring
  · filter_upwards [volume.ae_ne (0 : Plane)] with z hz
    have ht : Continuous (fun t => c.pt t z) :=
      c.cont.comp (continuous_id.prodMk continuous_const)
    exact tendsto_const_nhds.mul ((h.cont _ (c.ne_of_tangent 0 hz)).tendsto.comp (ht.tendsto _))

theorem probe_zero (h : Slice q a g) (ho : ∀ x, g (-x) = -g x) :
    probe r (c.row g 0) = 0 := by
  have he (z : Plane) : g (c.pt 0 z) = 0 := by
    have hs := ho (c.pt 0 z)
    rw [c.neg, neg_zero, ← c.turn_pt, h.even] at hs
    linarith
  simp [probe, row, he]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
