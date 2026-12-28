module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price.Ball
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform potential bounds for the two singularities of an ordered row. Spatial
volume and the integral on the moving ball are kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology Pointwise

namespace Insertion

open Metric Scaling.Collision Scaling.FirstZero.Pencil

variable {α d Δ : ℝ} {L : Set (Point 2)}

/-- The only dimensional constant for a single radial singularity. -/
def radialMass (α : ℝ) : ℝ := ∫ x in closedBall (0 : Point 2) 1, radius x ^ (-α)

theorem radialMass_nonneg (α : ℝ) : 0 ≤ radialMass α :=
  integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem radialMass_scale (α : ℝ) (hd : 0 < d) :
    (∫ x in closedBall (0 : Point 2) d, radius x ^ (-α)) =
      d ^ (3-α) * radialMass α := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have h := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : Point 2 => radius x ^ (-α)) (closedBall 0 1) hd
  rw [hdim, smul_closedBall d _ zero_le_one, smul_zero, Real.norm_of_nonneg hd.le,
    mul_one, smul_eq_mul] at h
  have he (x : Point 2) : radius (d • x) ^ (-α) = d ^ (-α) * radius x ^ (-α) := by
    rw [Geometry.radius_smul hd.le, Real.mul_rpow hd.le (show 0 ≤ radius x from Real.sqrt_nonneg _)]
  simp only [he, integral_const_mul] at h
  rw [sub_eq_add_neg, Real.rpow_add hd, show d ^ (3:ℝ) = d ^ (3:ℕ) from by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast d 3, mul_assoc]
  unfold radialMass
  rw [h, mul_inv_cancel_left₀ (pow_ne_zero 3 hd.ne')]

theorem radial_integral_le (hα : 0 < α) (hα' : α < 3)
    (hL : volume L ≠ ⊤) (hd : 0 < d) (p : Point 2) :
    IntegrableOn (fun z => radius (z-p) ^ (-α)) L ∧
      (∫ z in L, radius (z-p) ^ (-α)) ≤
        volume.real L * d^(-α) + d^(3-α) * radialMass α := by
  let g := powerKernel (α/2) p
  have he (z : Point 2) : radius (z-p) ^ (-α) = g z := by
    rw [← Geometry.radius_neg, neg_sub]
    unfold g powerKernel
    rw [show -2 * (α/2) = -α by ring, Geometry.interaction_radius]
  simp only [he]
  let J := (closedBall p d).indicator g
  have hi : Integrable J :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (kernel_ball_integrable (by linarith) (by linarith) p d)
  have hb (z : Point 2) : g z ≤ d^(-α) + J z := by
    by_cases hz : z ∈ closedBall p d
    · rw [show J z = g z from Set.indicator_of_mem hz g]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hd.le _)
    · rw [show J z = 0 from Set.indicator_of_notMem hz g, add_zero, ← he]
      rw [mem_closedBall, dist_eq_norm] at hz
      exact Real.rpow_le_rpow_of_nonpos hd
        ((not_le.mp hz).le.trans (norm_le_radius _)) (neg_nonpos.mpr hα.le)
  have hi₀ : Integrable (fun _ => d^(-α)) (volume.restrict L) := integrableOn_const hL
  have hi' : Integrable J (volume.restrict L) := hi.mono_measure Measure.restrict_le_self
  have H : IntegrableOn g L := by
    refine (hi₀.add hi').mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun z => ?_)
    · unfold g powerKernel Critical.Interaction.radius
      fun_prop
    · rw [Real.norm_of_nonneg (show 0 ≤ g z from kernel_nonneg _ _ _)]
      exact hb z
  refine ⟨H, (integral_mono H (hi₀.add hi') hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi₀ hi', setIntegral_const, smul_eq_mul]
  refine add_le_add le_rfl ((setIntegral_le_integral hi ?_).trans_eq ?_)
  · exact ae_of_all _ (Set.indicator_nonneg (fun z _ => kernel_nonneg _ _ _))
  · unfold J g
    rw [integral_indicator measurableSet_closedBall, kernel_ball_integral,
      show -2 * (α/2) = -α by ring]
    exact radialMass_scale α hd

/-- The row costs include a freely chosen splitting radius. -/
def rowCost (Δ d : ℝ) (L : Set (Point 2)) : ℝ :=
  volume.real L +
    (volume.real L * d^(-Δ) + d^(3-Δ) * radialMass Δ) +
    (volume.real L * d^(-(2*Δ)) + d^(3-2*Δ) * radialMass (2*Δ))

theorem rowControl (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : volume L ≠ ⊤) (hd : 0 < d) :
    OrderedControl Δ (volume.restrict L) (rowCost Δ d L) := by
  have hm : 0 ≤ volume.real L := measureReal_nonneg
  have ha : 0 ≤ volume.real L * d^(-Δ) + d^(3-Δ) * radialMass Δ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (radialMass_nonneg _))
  have hb : 0 ≤ volume.real L * d^(-(2*Δ)) + d^(3-2*Δ) * radialMass (2*Δ) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (radialMass_nonneg _))
  unfold rowCost
  refine ⟨by positivity, ?_, fun p => ?_, fun p => ?_⟩
  · rw [measureReal_def, Measure.restrict_apply_univ]
    exact (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right hb)
  · obtain ⟨hi, hk⟩ := radial_integral_le hΔ (by linarith) hL hd p
    exact ⟨hi, hk.trans ((le_add_of_nonneg_left hm).trans (le_add_of_nonneg_right hb))⟩
  · obtain ⟨hi, hk⟩ := radial_integral_le (α := 2*Δ) (by linarith) (by linarith) hL hd p
    rw [neg_mul]
    exact ⟨hi, hk.trans (le_add_of_nonneg_left (add_nonneg hm ha))⟩

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
