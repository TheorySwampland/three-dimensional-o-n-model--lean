module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Tilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The tilted one-point formula for every compact nonnegative
scalar test. Rescale the test to compare it with the full density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)
open Sphere.Probe (Reads valued valued_ae)
open Selection.Letter.Packet.Field.Plane (zeroMirror)

variable {Q : FieldLaw 2} {Δ c s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hc : Stress.ConformalLaw (Q.map fun ω => c • ω) Δ)

theorem weight_mul (Δ : ℝ) (x : P) :
    Sphere.weight (3-Δ) x * Sphere.weight Δ x = Sphere.weight 3 x := by
  rw [Sphere.weight,Sphere.weight,Sphere.weight,← Real.rpow_add (by positivity)]
  congr 1
  ring

theorem compact_bound {f : RealTest} (hf : Collision.Window f) (d : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, f x ≤ A * Sphere.weight d x := by
  have hc := f.continuous.div (smooth_weight d).continuous fun x => (weight_pos d x).ne'
  obtain ⟨B,hB⟩ := hf.1.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun x => ?_⟩
  by_cases hx : x ∈ tsupport ⇑f
  · exact (div_le_iff₀ (weight_pos d x)).mp ((le_abs_self _).trans
      ((hB x hx).trans (le_max_left _ _)))
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) (weight_pos d x).le

theorem valued_smul (r : ℝ) (f : RealTest) : valued hu (r • f) = r • valued hu f := by
  refine Lp.ext ?_
  filter_upwards [valued_ae hu (r • f),Lp.coeFn_smul r (valued hu f),valued_ae hu f]
    with ω h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃]
  rw [← map_smul]
  congr 1
  exact map_smul _ _ _

include hc

theorem below_mean {f : RealTest} (hf : Below Δ f) (T : ℝ) :
    ⟪tilt hu hm hΔ hz T,valued hu f⟫_ℝ =
      (∫ x, f x * Sphere.weight Δ x) * pressureSlope hu T := by
  let g := fun x => f x / Sphere.weight (3-Δ) x
  have hg : Mask g := by
    refine ⟨f.continuous.div (smooth_weight _).continuous fun x => (weight_pos _ x).ne',fun x =>
      ⟨div_nonneg (hf.range x).1 (weight_pos _ _).le,(div_le_one (weight_pos _ _)).mpr (hf.range x).2⟩⟩
  have hr : Reads hu f (valued hu f) :=
    ⟨fun _ => f,⟨fun _ => hf,.of_forall fun _ => tendsto_const_nhds⟩,tendsto_const_nhds⟩
  have he (x : P) : f x = Sphere.weight (3-Δ) x * g x :=
    (mul_div_cancel₀ _ (weight_pos _ _).ne').symm
  rw [blend_mean hu hm hΔ hz hc hg hf hr he]
  refine congrArg (· * pressureSlope hu T) (integral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  rw [← weight_mul Δ x,he x,mul_right_comm]

theorem test_mean {f : RealTest} (hf : Collision.Window f) (T : ℝ) :
    ⟪tilt hu hm hΔ hz T,valued hu f⟫_ℝ =
      (∫ x, f x * Sphere.weight Δ x) * pressureSlope hu T := by
  obtain ⟨A,ha,hA⟩ := compact_bound hf (3-Δ)
  have h : Below Δ (A⁻¹ • f : RealTest) := by
    refine ⟨(A⁻¹ • f : RealTest).continuous.measurable,fun x => ?_⟩
    change A⁻¹ * f x ∈ _
    exact ⟨mul_nonneg (inv_pos.mpr ha).le (hf.2 x),(inv_mul_le_iff₀ ha).mpr (hA x)⟩
  have he := below_mean hu hm hΔ hz hc h T
  rw [valued_smul,real_inner_smul_right] at he
  change _ = (∫ x, A⁻¹ * f x * Sphere.weight Δ x) * _ at he
  simp_rw [mul_assoc A⁻¹,integral_const_mul,mul_assoc A⁻¹] at he
  exact mul_left_cancel₀ (inv_pos.mpr ha).ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
