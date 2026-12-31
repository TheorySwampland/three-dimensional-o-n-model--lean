module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cylinder.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescaling both integration variables gains two minus the
scaling dimension in the horizontal radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cylinder

open Critical MeasureTheory Real Set Metric
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped ENNReal

variable {Δ A δ t : ℝ} {F : Point 2 → ℝ} {z : Point 2}

theorem change (hδ : 0 < δ) (z : Point 2) (Δ : ℝ) (F : Point 2 → ℝ) :
    energy Δ F = δ^6 * δ^(-2*Δ) * energy Δ (fun x => F (z + δ • x)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2 × Point 2)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2)) (volume : Measure (Point 2))
  let G (p : Point 2 × Point 2) := Collision.powerKernel Δ p.1 p.2 * F p.1 * F p.2
  have hd : Module.finrank ℝ (Point 2 × Point 2) = 6 := by simp [Point,Module.finrank_prod]
  have hh : energy Δ F = ∫ p : Point 2 × Point 2, δ^6 * G ((z,z) + δ • p) := by
    rw [integral_const_mul,Measure.integral_comp_smul volume (fun x => G ((z,z)+x)) δ,
      hd,smul_eq_mul,abs_of_pos (by positivity),mul_inv_cancel_left₀ (by positivity),
      integral_add_left_eq_self G (z,z)]
    rfl
  rw [hh,energy,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h₁ : radius (δ • (p.1-p.2)) = δ * radius (p.1-p.2) := by
    rw [Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul hδ.le,
      ← Stress.Geometry.interaction_radius]
  simp only [G,Collision.powerKernel,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_sub_add_left_eq_sub,← smul_sub,h₁,mul_rpow hδ.le (show 0 ≤ radius (p.1-p.2) from sqrt_nonneg _)]
  ring

theorem rescaled (hδ : 0 < δ) (Δ A t : ℝ) :
    δ^6 * δ^(-2*Δ) * ((A*(t/δ))^2 * scale Δ^2) =
      (A * scale Δ * δ^(2-Δ) * t)^2 := by
  have hp : (δ^(2-Δ))^2 = δ^4 * δ^(-2*Δ) := by
    rw [← rpow_mul_natCast hδ.le,Nat.cast_ofNat,show (2-Δ)*2 = 4 + -2*Δ by ring,rpow_add hδ,
      rpow_ofNat]
  simp only [mul_pow,hp]
  field_simp

theorem energy_le (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hz : z 0 = 0) (h : Upper (3-Δ) A F)
    (hf : ∀ x ∈ future, F x ≠ 0 → radius (x-z) ≤ δ ∧ x 0 ≤ t) :
    energy Δ (future.indicator F) ≤ (A*scale Δ * δ^(2-Δ) * t)^2 := by
  rw [change hδ z,← rescaled hδ]
  have hh : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  refine mul_le_mul_of_nonneg_left (unit hΔ (h.measurable.comp (by fun_prop)) hA
    (by positivity) (fun x => ?_) (fun x hx => ?_)) (by positivity)
  · rw [abs_of_nonneg (h.indicate.nonneg _)]
    exact (h.indicate.le _).trans (mul_le_of_le_one_right hA (Sphere.weight_le hh _))
  have hx' : z + δ • x ∈ future := by
    by_contra he
    exact hx (indicator_of_notMem he _)
  rw [indicator_of_mem hx'] at hx
  obtain ⟨h₁,h₂⟩ := hf _ hx' hx
  rw [add_sub_cancel_left,Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul hδ.le,
    ← Stress.Geometry.interaction_radius] at h₁
  change 0 < z 0 + δ*x 0 at hx'
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,zero_add] at h₂
  rw [hz,zero_add] at hx'
  exact ⟨(mul_le_mul_iff_right₀ hδ).mp (h₁.trans_eq (mul_one _).symm),
    (pos_of_mul_pos_right hx' hδ.le).le,(le_div_iff₀' hδ).mpr h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cylinder
