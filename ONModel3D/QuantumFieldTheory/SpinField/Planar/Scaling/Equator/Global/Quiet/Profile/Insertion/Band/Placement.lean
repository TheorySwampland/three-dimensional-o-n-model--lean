module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recenter a whole physical source band at its scalar insertion.
The reversal of the relative site matches the order used by the
magnetic contact estimate, with no sampled-kernel approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Observation.Estimate.Single (spin)

variable {F : Frame} {u v B : ℝ} {f : Point 2 → ℝ}

def bandSites (F : Frame) (u : ℝ) (z : Site) :=
  (Count.annulus (Count.inner (exp F.t) u)).image (fun y => z-y)

def bandWeight (F : Frame) (u v : ℝ) (z : Site) (f : Point 2 → ℝ) (y : Site) :=
  F.site (F.band u v z f) (z-y) * amp F.ν F.t

theorem band_sites (hu : 0 < u) (hv : v ∈ Icc u (2*u)) (ht : 128 ≤ u*exp F.t)
    (hm : F.ρ + exp (-F.t) ≤ u/2) (z : Site) (f : Point 2 → ℝ) :
    F.CoversField (F.band u v z f) (F.bandSites u z) := by
  intro x hx w hw
  have hi : u < dist x (F.position z) :=
    lt_of_not_ge fun h => hx (band_zero hu hv.1 (.inl h))
  have ho : dist x (F.position z) < 4*v :=
    lt_of_not_ge fun h => hx (band_zero hu hv.1 (.inr h))
  have he : dist (F.position z) (F.position w) = ‖z-w‖ / exp F.t := by
    rw [dist_eq_norm,← position_sub,position_norm]
  have hl := dist_triangle x (F.position w) (F.position z)
  rw [dist_comm x (F.position w),dist_comm (F.position w) (F.position z),he] at hl
  have hh := dist_triangle (F.position z) x (F.position w)
  rw [he,dist_comm (F.position z) x,dist_comm x (F.position w)] at hh
  have h₁ : u/2 < ‖z-w‖/exp F.t := by linarith only [hi,hl,hw,hm]
  have h₂ : ‖z-w‖/exp F.t ≤ 9*u := by linarith only [ho,hh,hw,hm,hv.2,hu]
  rw [lt_div_iff₀ (exp_pos _)] at h₁
  rw [div_le_iff₀ (exp_pos _)] at h₂
  refine Finset.mem_image.mpr ⟨z-w,Count.mem_annulus.mpr ⟨?_,?_⟩,sub_sub_cancel ..⟩
  · rw [mem_box_norm]
    push_cast
    linarith only [h₂,(Count.inner_bounds ht).2.2,ht]
  linarith only [h₁,(Count.inner_bounds ht).2.1,ht]

theorem band_sum (hρ : 0 < F.ρ) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (ht : 128 ≤ u*exp F.t) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (z : Site) (σ : SpinConfiguration 2) :
    F.field (F.band u v z f) σ =
      ∑ y ∈ Count.annulus (Count.inner (exp F.t) u),
        F.site (F.band u v z f) (z-y) * (σ (z-y)).val 0 := by
  rw [(band_sites hu hv ht hm z f).field_eq hρ (hf.band F z hu hv.1).integrable σ,
    bandSites,Finset.sum_image]
  intro i _ j _ e
  change z-i = z-j at e
  simpa only [sub_sub_cancel] using congrArg (fun a => z-a) e

theorem band_opposite (hρ : 0 < F.ρ) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (ht : 128 ≤ u*exp F.t) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (z : Site) :
    shift z F.A * F.field (F.band u v z f) =
      shift z ((amp F.ν F.t)⁻¹ • Count.opposite (Count.inner (exp F.t) u)
        (F.bandWeight u v z f) F.A 0) := by
  funext σ
  let τ := StatisticalMechanics.shift z σ
  change F.A τ * F.field (F.band u v z f) σ =
    (amp F.ν F.t)⁻¹ * Count.opposite (Count.inner (exp F.t) u) (F.bandWeight u v z f) F.A 0 τ
  rw [band_sum hρ hu hv ht hm hf,Count.opposite,Finset.sum_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : shift (-y) (spin 0) τ = (σ (z-y)).val 0 := by
    change (σ (z+(-y+0))).val 0 = _
    rw [add_zero,sub_eq_add_neg]
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,he,bandWeight]
  have hp := amp_pos F.ν F.t
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
