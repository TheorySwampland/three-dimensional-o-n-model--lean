module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Soft
import Mathlib.Tactic.Linarith

/-! Adding a nonnegative source has larger partition ratio when both
the graph and the background field are enlarged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction.WallGate Stress.Fixed.Gap
open Screen Screen.Positive
open Critical.AxialComparison (compare_endpoints)
open Twist (graphWeight)

variable {Ω D : Finset Site} {E : Type} [Fintype E]
    (x y : E → ↥Ω) {J J' : E → ℝ} {a b v : Site → ℝ}

private theorem slope_at (J : E → ℝ) (a v : Site → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (Dose.Z (graphWeight x y J) (a + s • v)))
      (∑ i : ↥Ω, v i.val * Dose.m (graphWeight x y J) (a + t • v) i) t := by
  have he (s : ℝ) : values Ω (a + s • v) = values Ω a + s • values Ω v := rfl
  have hm (i : ↥Ω) : Dose.m (graphWeight x y J) (a + t • v) i =
      Plane.M x y J (values Ω (a + t • v)) 0 0 i := by
    rw [Dose.m_eq,Plane.M,Plane.action_zero]
    rfl
  simp only [Z_graph,hm]
  have hd := Plane.projection_mean x y J (values Ω (a + t • v)) 0 (values Ω v) 0
  change HasDerivAt _ (∑ i, values Ω v i * Plane.M x y J (values Ω (a + t • v)) 0 0 i) _
  rw [← hd]
  simp only [he,Plane.Z,Plane.action_shiftX]
  exact LeeYang.log_partition_deriv (Plane.continuous_action _ _ _ _ _)
    (LeeYang.continuous_projection _ _) _

theorem ratio_increase (hJ : 0 ≤ J) (h : J ≤ J') (ha : 0 ≤ a) (hb : a ≤ b) (hv : 0 ≤ v) :
    Dose.Z (graphWeight x y J) (a+v) / Dose.Z (graphWeight x y J) a ≤
      Dose.Z (graphWeight x y J') (b+v) / Dose.Z (graphWeight x y J') b := by
  have hm := compare_endpoints (fun t => (slope_at x y J' b v t).sub (slope_at x y J a v t)) (by
    intro t ht
    refine sub_nonneg.mpr (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv i.val))
    exact Dose.m_mono x y hJ h (add_nonneg ha (smul_nonneg ht.1 hv)) (add_le_add_left hb _) i)
  simp only [Pi.sub_apply,zero_smul,one_smul,add_zero] at hm
  rw [← Real.log_le_log_iff
    (div_pos (Dose.Z_pos ..) (Dose.Z_pos ..)) (div_pos (Dose.Z_pos ..) (Dose.Z_pos ..)),
    Real.log_div (Dose.Z_pos ..).ne' (Dose.Z_pos ..).ne',
    Real.log_div (Dose.Z_pos ..).ne' (Dose.Z_pos ..).ne']
  linarith only [hm]

theorem mean_ratio (o : ↥Ω) (hD : D ⊆ Ω) (a : Site → ℝ) (hs : ∀ x ∉ D, v x = 0) :
    Price.mean D a (Price.weight Ω v) =
      Dose.Z (induced betaChi o D) (part D a + v) / Dose.Z (induced betaChi o D) (part D a) := by
  have he : sample Ω (Price.weight Ω v) = Pressure.field v := by
    funext z
    simpa [tilt,Dose.weight,Price.weight] using
      congrFun (Exterior.sample_signal (Ω := Ω) 1 v 0) z
  rw [← average_graph (F := Price.weight Ω v) o hD a (Exterior.continuous_signal ..) (Price.weight_support Ω hs),
    he,Twist.average,Dose.Z,weight_add,mul_comm (Dose.weight _ _)]
  rfl

theorem ratio_le (o : ↥Ω) (hD : D ⊆ Ω) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hs : ∀ x ∉ D, v x = 0) :
    Price.mean D a (Price.weight Ω v) ≤ Price.mean Ω a (Price.weight Ω v) := by
  have h₀ : ∀ x ∉ Ω, v x = 0 := fun x hx => hs x fun he => hx (hD he)
  have hb : part D a ≤ part Ω a := by
    intro x
    by_cases hx : x ∈ D
    · simp [part,hx,hD hx]
    · rw [part,ite_eq_right hx]
      exact part_nonneg Ω ha x
  have hp := NonGaussian.Threshold.betaChi_pos.le
  rw [mean_ratio o hD a hs,mean_ratio o (Finset.Subset.refl Ω) a h₀]
  exact ratio_increase (first o) (last o) (XY.freeCoupling_nonneg hp D Ω)
    (XY.freeCoupling_le hp le_rfl hD) (part_nonneg D ha) hb hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
