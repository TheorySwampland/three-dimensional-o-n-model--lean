module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Depth
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Keep the smoothed magnetic test at its original radius while moving
the insertion to a smaller prediction wall. The same identity applies
to a continuous observation of a more distant true wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Critical Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Trim (clip_bound)
open Magnify (Ready)
open scoped Topology

variable {R : Row} {G : ℝ → ℝ} {H A : Dipole} {X Y : Observable}
  {x y r T z C M : ℝ}

theorem exterior (R : Row) (G : ℝ → ℝ) (H : Dipole) (r z : ℝ) (hx : y ≤ x)
    (hY : ∀ σ η, Y (fillRegion (box (R.radius x-1)) σ η) = Y σ) :
    pairing R.state (z • R.prediction G H r y) Y = z * entry R G H r Y := by
  have hu := Cut.box_subset (Nat.sub_le_sub_right (R.radius_mono hx) 1)
  have h (σ η) : Y (fillRegion (box (R.radius y-1)) σ η) = Y σ := by
    let τ := fillRegion (box (R.radius y-1)) σ η
    let ξ : Pattern 2 (box (R.radius x-1)) := fun u => τ u.val
    have ht : fillRegion (box (R.radius x-1)) σ ξ = τ := by
      funext u
      by_cases h : u ∈ box (R.radius x-1)
      · exact dite_eq_left h
      simp only [τ,fillRegion,dite_eq_right h,dite_eq_right (mt (@hu u) h)]
    exact (congrArg Y ht).symm.trans (hY σ ξ)
  simp only [pairing, entry, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  exact congrArg (z * ·) (integral_predict_outer R.β (R.radius y) (R.probe G H r) Y h).symm

theorem clipped_pair (R : Row) (G : ℝ → ℝ) (H : Dipole) (hA : A.Outside)
    (r z T : ℝ) (hx : 0 < x) (hy : y ≤ x) :
    pairing R.state (z • R.prediction G H r y) (clipped T (R.test G A x)) =
      pickup R G H A r x z T := by
  refine exterior R G H r z hy ?_
  intro σ η
  exact congrArg (Stress.Fixed.Construction.Trim.clip T)
    (outer_fill R.raw R.z R.pos G hA hx σ η)

theorem wall_pair (R : Row) (G : ℝ → ℝ) (H : Dipole) (r z : ℝ) (hx : 0 ≤ x)
    (h : angle R x Y) :
    pairing R.state (z • R.prediction G H r x) Y = z * entry R G H r Y := by
  refine exterior R G H r z (le_mul_of_one_le_left hx (by norm_num : (1:ℝ) ≤ 64)) ?_
  exact fun _ _ => h.1 fun _ hx' => dite_eq_right (Finset.mem_sdiff.mp hx').2

theorem pickup_le (h : Ready R C M) (hC : 0 < C)
    (hH : H.Inside) (hA : A.Outside) (hr : 1 ≤ r) (hx : r ≤ x)
    (hz : 0 < z) (hT : 0 < T) :
    |pickup R G H A r x z T| ≤ T*C*(z*R.cost G H r x) := by
  rw [← clipped_pair R G H hA r z T (zero_lt_one.trans_le (hr.trans hx)) le_rfl]
  let F := R.prediction G H r x
  let Y := clipped T (R.test G A x)
  have hi := F.continuous.abs.integrable_of_hasCompactSupport
    (μ := R.state.toMeasure) (.of_compactSpace _)
  have he (σ) : |(z • F : Observable) σ * Y σ| ≤ T*(z*|F σ|) := by
    rw [abs_mul, ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hz, mul_comm T]
    exact mul_le_mul_of_nonneg_left (clip_bound hT.le _) (by positivity)
  have hu := integral_mono (integrable_mul R.state (z • F) Y).abs
    ((hi.const_mul z).const_mul T) he
  rw [integral_const_mul,integral_const_mul] at hu
  have ht := R.radius_pos (hr.trans hx)
  have hd := (R.prediction_depends G hH h.mesh hr hx).mono
    (Finset.coe_subset.mpr (show R.boundary x ⊆ box (R.radius x) from Finset.sdiff_subset))
  have hv := (h.pin _ ht).whole h.nonneg hC ht hd
  exact (abs_integral_le_integral_abs.trans hu).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hz.le) hT.le).trans_eq
      (by rw [mul_left_comm z C, ← mul_assoc]; rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
