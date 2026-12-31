module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Noise.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A bounded source in a cylinder of unit radius gains one power
of its height in the mean square norm. -/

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

def base := (closedBall (0:Plane) 1).indicator (fun _ => (1:ℝ))

theorem bounded (p : Plane) : base p ∈ Icc (0:ℝ) 1 := by
  by_cases hp : p ∈ closedBall (0:Plane) 1 <;> simp [base,hp]

def scale (Δ : ℝ) := sqrt (flat (2*Δ) base).toReal

theorem finite (hΔ : Δ ∈ Ioo (0:ℝ) 1) : flat (2*Δ) base < ∞ := by
  refine flat_lt_top (by linarith only [hΔ.1]) (by linarith only [hΔ.2])
    (measurable_const.indicator measurableSet_closedBall) ?_ (B := 1) ?_
  · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  intro p
  rw [abs_of_nonneg (bounded p).1]
  exact (bounded p).2

theorem unit (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hF : Measurable F) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hf : ∀ x, |F x| ≤ A)
    (h : ∀ x, F x ≠ 0 → radius x ≤ 1 ∧ x 0 ∈ Icc 0 t) :
    energy Δ F ≤ (A*t)^2 * scale Δ^2 := by
  have he : ENNReal.ofReal (energy Δ F) ≤ flat (2*Δ) (fun p => A*t*base p) := by
    refine energy_le_flat hΔ.1 hF fun p => ?_
    have hi (u : ℝ) : ‖F (event.symm (u,p))‖ₑ ≤
        (Icc 0 t).indicator (fun _ => ENNReal.ofReal (A*base p)) u := by
      by_cases hm : F (event.symm (u,p)) = 0
      · rw [hm,eNorm_zero]
        exact zero_le
      obtain ⟨hr,hu⟩ := h _ hm
      rw [show event.symm (u,p) 0 = u from congrArg Prod.fst (event.apply_symm_apply _)] at hu
      have hp : ‖p‖ ≤ radius (event.symm (u,p)) := by
        have hv := Rigid.Special.Axis.Transfer.norm_sub_le_event_radius u 0 p 0
        rwa [sub_zero,show event.symm ((0:ℝ),(0:Plane)) = 0 from event.symm.map_zero,sub_zero] at hv
      rw [indicator_of_mem hu,base,indicator_of_mem (mem_closedBall.mpr
        (show dist p 0 ≤ 1 by rw [dist_zero_right]; exact hp.trans hr)),mul_one]
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hf _)
    refine (lintegral_mono hi).trans_eq ?_
    rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,sub_zero,
      ← ENNReal.ofReal_mul (mul_nonneg hA (bounded p).1),
      Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg hA ht) (bounded p).1)]
    rw [mul_right_comm]
  rw [flat_smul,Real.eNorm_of_nonneg (mul_nonneg hA ht),
    ← ENNReal.ofReal_toReal (finite hΔ).ne,← ENNReal.ofReal_pow (mul_nonneg hA ht),
    ← ENNReal.ofReal_mul (by positivity)] at he
  rw [scale,sq_sqrt ENNReal.toReal_nonneg]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cylinder
