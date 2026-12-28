module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Packet

/-! # Evaluation of a Gaussian tangential square -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

def probe (r : ℝ) (f : Plane → ℝ) : ℝ := ∫ z, heat r z * f z

variable {f : Plane → ℝ} {r C : ℝ}

theorem probe_integrable (hr : 0 < r) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C) :
    Integrable (fun z => heat r z * f z) := by
  refine ((heat_integrable (by decide : 0 < 2) hr).mul_const C).mono'
    ((continuous_heat r).mul hf).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos _ _)]
  exact mul_le_mul_of_nonneg_left (hb z) (heat_pos _ _).le

theorem heat_pair (r : ℝ) (z y : Plane) :
    heat (2*r) (z+y) * heat (2*r) y =
    heat r z * heat (4*r) (y + (1/2 : ℝ) • z) := by
  unfold heat
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_comm y z,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  ring

theorem PlaneGram.probe_nonneg (h : PlaneGram f) (hr : 0 < r) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ C) : 0 ≤ probe r f := by
  let F (p : Plane × Plane) := heat (2*r) p.1 * heat (2*r) p.2 * f (p.1 - p.2)
  let T (p : Plane × Plane) := (p.1+p.2, p.2)
  have hT : MeasurePreserving T (volume : Measure (Plane × Plane)) volume :=
    measurePreserving_add_prod volume volume
  have he : MeasurableEmbedding T := by
    let e : Plane × Plane ≃ᵐ Plane × Plane :=
      { toFun := T
        invFun := fun p => (p.1-p.2, p.2)
        left_inv := by intro x; simp [T]
        right_inv := by intro x; simp [T]
        measurable_toFun := hT.measurable
        measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
    exact e.measurableEmbedding
  have hw : Integrable (heat (E := Plane) (2*r)) := heat_integrable (by decide) (by positivity)
  have hi : Integrable F := by
    refine ((hw.mul_prod hw).mul_const C).mono'
      (Continuous.aestronglyMeasurable (by unfold F heat; fun_prop)) (.of_forall fun p => ?_)
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (heat_pos _ _) (heat_pos _ _))]
    exact mul_le_mul_of_nonneg_left (hb _) (mul_pos (heat_pos _ _) (heat_pos _ _)).le
  have hn : 0 ≤ ∫ p, F (T p) := by
    rw [hT.integral_comp he]
    exact h.packet (by positivity) hf hb
  have htrans : Integrable (F ∘ T) (volume.prod volume) :=
    (hT.integrable_comp_emb he).mpr hi
  change 0 ≤ ∫ p, (F ∘ T) p ∂volume.prod volume at hn
  rw [integral_prod _ htrans] at hn
  simp only [Function.comp_apply, T, F, add_sub_cancel_right, heat_pair,
    integral_mul_const, integral_const_mul, integral_add_right_eq_self] at hn
  have hm : 0 < ∫ y : Plane, heat (4*r) y := heat_mass (by decide) (by positivity)
  apply nonneg_of_mul_nonneg_left _ hm
  rw [probe, ← integral_mul_const]
  exact hn.trans_eq (integral_congr_ae (.of_forall fun z => by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
