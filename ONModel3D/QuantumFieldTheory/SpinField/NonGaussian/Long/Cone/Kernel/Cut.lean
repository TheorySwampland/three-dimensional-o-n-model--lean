module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Positive
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Bounded truncations of the potential kernel. Moving the pole is continuous in the supremum norm because the kernel vanishes at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {x y z : Space} {n m : ℕ}

theorem Green.vanish (h : Green U) : Tendsto U (cocompact Space) (𝓝 0) := by
  obtain ⟨e,he⟩ := exists_norm_eq Space (zero_le_one (α := ℝ))
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have ht : Tendsto (fun z : Space => (ENNReal.ofReal ‖z‖)⁻¹ * U e) (cocompact Space) (𝓝 0) := by
    have hi : Tendsto (fun z : Space => (ENNReal.ofReal ‖z‖)⁻¹) (cocompact Space) (𝓝 0) := by
      rw [← ENNReal.inv_top]
      exact (ENNReal.tendsto_ofReal_atTop.comp tendsto_norm_cocompact_atTop).inv
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hi (.inr (h.finite e he0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
  have hp := zero_lt_one.trans_le hz
  rw [h.radial z (‖z‖•e) (by rw [norm_smul,norm_norm,he,mul_one])]
  exact h.dilate _ hz e

/-- The kernel capped at height n. -/
def trunc (U : Space → ℝ≥0∞) (n : ℕ) (z : Space) : ℝ := (min (U z) n).toReal

theorem trunc_ofReal (U : Space → ℝ≥0∞) (n : ℕ) (z : Space) :
    ENNReal.ofReal (trunc U n z) = min (U z) n :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))

theorem trunc_nonneg (U : Space → ℝ≥0∞) (n : ℕ) (z : Space) : 0 ≤ trunc U n z :=
  ENNReal.toReal_nonneg

theorem trunc_le (U : Space → ℝ≥0∞) (n : ℕ) (z : Space) : trunc U n z ≤ n := by
  have hk := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (U z) n)
  rwa [ENNReal.toReal_natCast] at hk

theorem trunc_mono (U : Space → ℝ≥0∞) (hn : n ≤ m) (z : Space) : trunc U n z ≤ trunc U m z :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _))
    (min_le_min_left _ (by exact_mod_cast hn))

theorem Green.trunc_continuous (h : Green U) (n : ℕ) : Continuous (trunc U n) :=
  ENNReal.continuousOn_toReal.comp_continuous (h.continuous.min continuous_const) fun _ =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)

theorem Green.trunc_uniform (h : Green U) (n : ℕ) : UniformContinuous (trunc U n) := by
  refine (h.trunc_continuous n).uniformContinuous_of_tendsto_cocompact (x := 0) ?_
  have ht : Tendsto (fun z => min (U z) n) (cocompact Space) (𝓝 0) := by
    simpa only [zero_min] using! h.vanish.min (tendsto_const_nhds (x := (n:ℝ≥0∞)))
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- The capped kernel with pole at y. -/
def Green.pole (h : Green U) (n : ℕ) (y : Space) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => trunc U n (z-y))
    ((h.trunc_continuous n).comp (continuous_id.sub continuous_const)) n fun z => by
      rw [Real.norm_of_nonneg (trunc_nonneg ..)]; exact trunc_le ..

theorem Green.pole_apply (h : Green U) (n : ℕ) (y z : Space) :
    h.pole n y z = trunc U n (z-y) := rfl

theorem Green.pole_continuous (h : Green U) (n : ℕ) : Continuous (h.pole n) := by
  refine Metric.continuous_iff.mpr fun y ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (h.trunc_uniform n) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun w hw => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun z => ?_
  rw [h.pole_apply,h.pole_apply]
  refine (hd ?_).le
  rwa [dist_sub_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
