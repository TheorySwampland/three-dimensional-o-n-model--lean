module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Inside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The signed radial coefficients have uniformly bounded absolute
mass even at a center between lattice sites. Translate the patch by
one of its own sites for the counting estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def weight (n : ℕ) (h : ℝ) (x : Point 2) (a : Site) :=
  (mesh n).val^3 * Probe.profile (mesh n) h (position (mesh n) a - x)

theorem signal_sum (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 1 ≤ (n:ℝ)*h) (x : Point 2) (d : Fin 2) :
    signal z (mesh n) h x d =
      ∑ v ∈ patch (mesh n) x (8*h), (weight n h x v * (z (mesh n)).val) • shift v (spin d) := by
  have hb : (mesh n).val ≤ h := by
    rw [mesh_val hn,inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hn)]
    linarith
  funext σ
  rw [signal,Function.comp_apply,Probe.signal,Probe.sample,
    tsum_eq_sum (s := patch (mesh n) x (8*h)),Finset.sum_apply]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [color_zero,Pi.smul_apply,smul_eq_mul,weight]
    have he : shift v (spin d) σ = (σ v).val d := by
      change (σ (v+0)).val d = _
      rw [add_zero]
    rw [he]
    ring
  intro v hv
  have hz : Probe.profile (mesh n) h (position (mesh n) v - x) = 0 := by
    by_contra he
    have hm := Support.profile_support hh hb (subset_tsupport _ he)
    rw [Metric.mem_closedBall,dist_zero_right] at hm
    exact hv (mem_patch.mpr hm)
  rw [hz,zero_mul,mul_zero]

private theorem patch_count (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (x : Point 2) :
    ((patch (mesh n) x (8*h)).card : ℝ) ≤ (35 * ((n:ℝ)*h))^3 := by
  let Q := patch (mesh n) x (8*h)
  let r := ⌈16*((n:ℝ)*h)⌉₊
  rcases Q.eq_empty_or_nonempty with hQ | ⟨a,ha⟩
  · change (Q.card : ℝ) ≤ _
    rw [hQ,Finset.card_empty,Nat.cast_zero]
    positivity
  have hv : Q.image (fun v => v-a) ⊆ box r := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have he : position (mesh n) (u-a) =
        position (mesh n) u - x - (position (mesh n) a - x) := by
      rw [sub_sub_sub_cancel_right]
      funext i
      simp only [position,Pi.sub_apply,Int.cast_sub,mul_sub]
    have hp := norm_sub_le (position (mesh n) u - x) (position (mesh n) a - x)
    have he' : ‖position (mesh n) (u-a)‖ = (mesh n).val * ‖u-a‖ := norm_sample_site _ _
    rw [← he,he',mesh_val hn,inv_mul_le_iff₀ (by positivity)] at hp
    have hm := add_le_add (mem_patch.mp hu) (mem_patch.mp ha)
    exact mem_box_norm.mpr ((hp.trans ((mul_le_mul_of_nonneg_left hm
      (Nat.cast_nonneg n)).trans_eq (show (n:ℝ) * (8*h + 8*h) = 16*(n*h) by ring))).trans
        (Nat.le_ceil _))
  have hc := Finset.card_le_card hv
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun v : Site => v-a) from fun _ _ e => by simpa using congrArg (· + a) e),box_card] at hc
  have he := Nat.ceil_lt_add_one (show 0 ≤ 16*((n:ℝ)*h) by positivity)
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  push_cast
  unfold r
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem profile_eval (b : Spacing) (h : ℝ) (x : Point 2) :
    Response.Probe.profile b h x =
      ∫ t in Response.Cell.cube, Response.Probe.bump h (x + b.val • t) := rfl

private theorem profile_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Spacing, ∀ h : ℝ, 0 < h → ∀ x : Point 2,
      |Response.Probe.profile b h x| ≤ (h^3)⁻¹ * C := by
  obtain ⟨C,hC⟩ := Response.Smoothing.compact_kernel.exists_bound_of_continuous
    Response.Smoothing.smooth_kernel.continuous
  refine ⟨max C 1,by positivity,fun b h hh x => ?_⟩
  rw [profile_eval,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const Response.Cell.compact_cube.measure_lt_top
    (C := (h^3)⁻¹ * max C 1) ?_).trans_eq (by rw [Response.Cell.cube_mass,mul_one])
  intro y _
  change ‖(h^3)⁻¹ * Response.Smoothing.kernel (h⁻¹ • (x + b.val • y))‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (h^3)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left ..)) (by positivity)

theorem sensor_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {h : ℝ}, 0 < n → 0 < h → 1 ≤ (n:ℝ)*h → ∀ x,
      ∑ v ∈ patch (mesh n) x (8*h), |weight n h x v| ≤ C := by
  obtain ⟨C,hC,hp⟩ := profile_bound
  refine ⟨35^3 * C,by positivity,fun {n h} hn hh hℓ x => ?_⟩
  refine (Finset.sum_le_sum (s := patch (mesh n) x (8*h)) (fun v _ => show
    |weight n h x v| ≤ (mesh n).val ^ 3 * ((h^3)⁻¹ * C) from ?_)).trans ?_
  · rw [weight,abs_mul,abs_of_pos (pow_pos (mesh n).property 3)]
    exact mul_le_mul_of_nonneg_left (hp _ _ hh _) (pow_nonneg (mesh n).property.le _)
  rw [Finset.sum_const,nsmul_eq_mul,mesh_val hn]
  exact (mul_le_mul_of_nonneg_right (patch_count hn hh hℓ x) (by positivity)).trans_eq
    (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
