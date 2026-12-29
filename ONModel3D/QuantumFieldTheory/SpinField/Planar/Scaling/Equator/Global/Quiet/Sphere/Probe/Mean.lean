module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cap.Mass
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging a local magnetic window over all sphere centers gives
the full insertion times the mass of the cap. This identity holds in
the original field Hilbert space, before applying the source tilt. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ} {q : Point 2 → ℝ}

private theorem average_kernel (s : ℝ) {D : Point 2 × Point 2 → ℝ} (hd : Integrable D) :
    (∫ a, ∫ x, weight 3 a * D x * cap s a x.2) = capMass s * ∫ x, D x := by
  have hm : Measurable (fun x : Point 2 × Point 2 × Point 2 => cap s x.1 x.2.2) := by
    unfold cap chord QFTInfra.Foundation.radius
    apply (Real.smoothTransition.contDiff (n := ⊤)).continuous.measurable.comp
    fun_prop
  have hw := weight_integrable (by norm_num : (3/2:ℝ) < 3)
  have hi : Integrable (fun x : Point 2 × Point 2 × Point 2 =>
      weight 3 x.1 * D x.2 * cap s x.1 x.2.2) (volume.prod volume) := by
    refine (hw.mul_prod hd).norm.mono'
      ((hw.mul_prod hd).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (cap_mem s x.1 x.2.2).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (cap_mem s x.1 x.2.2).2
  rw [integral_integral_swap (f := fun a x => weight 3 a * D x * cap s a x.2) hi,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp_rw [mul_right_comm (weight 3 _) (D x),cap_comm s _ x.2]
  rw [integral_mul_const,capMass_eq]

theorem patch_mean_inner (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)
    (s : ℝ) {X : Lp ℝ 2 μ.toMeasure} (hx : Reads hu q X) (hb : Below Δ q) :
    ⟪X,∫ a, weight 3 a • patch hu s a⟫_ℝ = capMass s * ⟪X,wholeLp hu hz⟫_ℝ := by
  rw [← integral_inner (integrable_patch hu hΔ s),hx.gram (reads_whole hu hΔ hz) hΔ]
  refine Eq.trans ?_ (average_kernel s (hb.integrable (below_weight Δ) hΔ))
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [real_inner_smul_right,hx.gram (reads_patch hu hΔ s a) hΔ,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [product,localWeight,mul_assoc]

theorem patch_mean (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)
    (s : ℝ) :
    (∫ a, weight 3 a • patch hu s a) = capMass s • wholeLp hu hz := by
  let D := (∫ a, weight 3 a • patch hu s a) - capMass s • wholeLp hu hz
  have h {p : Point 2 → ℝ} {X : Lp ℝ 2 μ.toMeasure} (hx : Reads hu p X) (hb : Below Δ p) :
      ⟪D,X⟫_ℝ = 0 := by
    rw [real_inner_comm]
    unfold D
    rw [inner_sub_right,real_inner_smul_right,patch_mean_inner hu hΔ hz s hx hb,sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪D,(∫ a, weight 3 a • patch hu s a) - capMass s • wholeLp hu hz⟫_ℝ = 0
  rw [inner_sub_right,real_inner_smul_right,h (reads_whole hu hΔ hz) (below_weight Δ),
    mul_zero,sub_zero,← integral_inner (integrable_patch hu hΔ s)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with a
  rw [real_inner_smul_right,h (reads_patch hu hΔ s a) (below_local Δ s a),mul_zero,Pi.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
