module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Project.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground.Trace

/-! On the neutral space the heat flow splits into its vacuum
projection and a uniformly contractive rescaled remainder. The latter
converges strongly to the centered bottom projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d e t : ℝ} {x y : Magnetic K Δ}

open Double (line line_apply)
open Thermal.Infrared.Wedge.Ground (vacuum_mem)

def residual (K : Kernel 2) (Δ d s : ℝ) : Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  (s^d)⁻¹ • (flow (magneticExtension K) Δ s).comp (centered K Δ).starProjection

theorem projected_center (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1)
    (hx : x ∈ neutral K Δ) :
    (centered K Δ).starProjection x = x - line (vacuum K Δ) x := by
  rw [line_apply,real_inner_comm x]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (centered_iff.mpr ⟨?_,?_⟩) ?_
  · exact (neutral K Δ).sub_mem hx ((neutral K Δ).smul_mem _ (vacuum_mem K Δ))
  · rw [inner_sub_left,real_inner_smul_left,hv,mul_one,sub_self]
  intro y hy
  rw [sub_sub_cancel,real_inner_smul_left,real_inner_comm y,
    (centered_iff.mp hy).2,mul_zero]

variable (p : Profile K Δ)
include p

theorem expansion (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1) (ht : UnitRadius t)
    (hx : x ∈ neutral K Δ) :
    flow (magneticExtension K) Δ t x =
      line (vacuum K Δ) x + t^d • residual K Δ d t x := by
  rw [residual,smul_apply,ContinuousLinearMap.comp_apply,
    smul_inv_smul₀ (Real.rpow_pos_of_pos ht.1 d).ne',projected_center hv hx,
    line_apply,map_sub,map_smul,flow_vacuum p.geometry ht]
  abel

variable (h : Bottom K Δ d)
include h

theorem Bottom.residual_bound (ht : UnitRadius t) : ‖residual K Δ d t‖ ≤ 1 := by
  refine (residual K Δ d t).opNorm_le_bound zero_le_one fun v => ?_
  have hp := Real.rpow_pos_of_pos ht.1 d
  rw [residual,smul_apply,ContinuousLinearMap.comp_apply,
    norm_smul_of_nonneg (inv_pos.mpr hp).le,one_mul,inv_mul_le_iff₀ hp]
  exact (h.decay p ht ((centered K Δ).starProjection_apply_mem _)).trans
    (mul_le_mul_of_nonneg_left ((centered K Δ).norm_starProjection_apply_le _) hp.le)

theorem Bottom.residual_limit [(front K Δ d).HasOrthogonalProjection] (v : Magnetic K Δ) :
    Tendsto (fun s : ℝ => residual K Δ d s v) (𝓝[>] 0)
      (𝓝 ((front K Δ d).starProjection v)) := by
  let y := (centered K Δ).starProjection v
  have hy : y ∈ centered K Δ := (centered K Δ).starProjection_apply_mem _
  have hq : (front K Δ d).starProjection v =
      Energy.cut p.geometry.conformal p.geometry.bounded d y := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (centered_cut p d hy) ?_
    intro z hz
    have hc : ⟪v-y,z⟫_ℝ = 0 := (centered K Δ).starProjection_inner_eq_zero _ _ hz.1
    have hb := Energy.cut_perp p.geometry.conformal p.geometry.bounded d y z hz.2
    rw [real_inner_comm] at hb
    rw [← sub_add_sub_cancel v y,inner_add_left,hc,hb,zero_add]
  rw [hq]
  exact h.limit p hy

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
