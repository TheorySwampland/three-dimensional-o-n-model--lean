module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.State
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! First variation of the generating function for the pair of
hemispheres. The Taylor error is quadratic in the separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere (half whole)
open Real (exp exp_pos)

variable {Q : FieldLaw 2} {c Δ s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hc : Stress.ConformalLaw (Q.map fun ω => c • ω) Δ)
    (hv : ∀ s, MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)
open Sphere (free exp_free half_laplace whole_laplace)
open Selection.Letter.Packet.Field.Annulus (move_zero)

theorem advance_zero (ω : Field 2) : advance hu 0 ω = half hu ω := by
  rw [advance,tick_zero,move_zero]

theorem joint_zero (ω : Field 2) : joint hu 0 ω = whole hu ω := by
  rw [joint,advance_zero,whole]

def partition (T s : ℝ) := ∫ ω, exp (T*joint hu s ω) ∂Q.toMeasure

include hΔ hz hm

theorem partition_zero (T : ℝ) : partition hu T 0 = exp (free hu T) := by
  simp only [partition,joint_zero,exp_free hu hm (dimension hΔ) hz]

include hv hc in
theorem linear (s T : ℝ) :
    (∫ ω, (advance hu s ω - half hu ω) * exp (T*whole hu ω) ∂Q.toMeasure) =
      (Mean.mass Δ (tick s) - Mean.mass Δ (tick 0)) * Mean.pressureSlope hu T := by
  rw [sub_mul (Mean.mass Δ (tick s)),← Mean.moved_mean hu hm (dimension hΔ) hz hc (hv s),
    ← Mean.moved_mean hu hm (dimension hΔ) hz hc (hv 0),← inner_sub_right,
    Mean.tilt_inner]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Mean.moved hu (hv s)) (Mean.moved hu (hv 0)),
    Mean.moved_ae hu (hv s),Mean.moved_ae hu (hv 0)] with ω h h₁ h₂
  rw [h,Pi.sub_apply,h₁,h₂]
  change _ = (advance hu s ω - advance hu 0 ω) * _
  rw [advance_zero]

include hv hc in
theorem partition_bound (hs : s ∈ Ioc (0:ℝ) 1) (T : ℝ) :
    |partition hu T s - partition hu T 0 - T * ((Mean.mass Δ (tick s) - Mean.mass Δ (tick 0)) *
      Mean.pressureSlope hu T)| ≤ errorBound (2*scale hu) (2*budget Δ) T T * s^2 := by
  have h := half_laplace hu hm (dimension hΔ) T
  have hi : Integrable (fun ω => exp (T*joint hu s ω)) Q.toMeasure := by
    simp only [joint,mul_add,Real.exp_add]
    exact (h.comp_measurePreserving (hv s)).integrable_mul (h.comp_measurePreserving hz)
  have hj := whole_laplace hu hm (dimension hΔ) hz T
  have hk : Integrable (fun ω => (advance hu s ω - half hu ω) * exp (T*whole hu ω)) Q.toMeasure :=
    (((Lp.memLp (half hu)).comp_measurePreserving (hv s)).sub (Lp.memLp (half hu))).integrable_mul
      (Sphere.Probe.whole_square hu hm (dimension hΔ) hz T)
  have hl := joint_bound hu hm hΔ hz (hv s) hs T
  have hsub : Integrable (fun ω => exp (T*joint hu s ω) - exp (T*whole hu ω)) Q.toMeasure :=
    hi.sub hj
  rw [integral_sub hsub (hk.const_mul T),integral_const_mul,integral_sub hi hj,
    linear hu hm hΔ hz hc hv] at hl
  simpa only [partition,joint_zero] using hl

omit hm hz in
theorem partition_deriv (T : ℝ) (h : ∀ s ∈ Ioc (0:ℝ) 1,
    |partition hu T s - partition hu T 0 - T * ((Mean.mass Δ (tick s) - Mean.mass Δ (tick 0)) *
      Mean.pressureSlope hu T)| ≤ errorBound (2*scale hu) (2*budget Δ) T T * s^2) :
    HasDerivWithinAt (partition hu T)
      (T * (-(2 * π * Δ / 3) * Mean.pressureSlope hu T)) (Ici 0) 0 := by
  let C := errorBound (2*scale hu) (2*budget Δ) T T
  let f := partition hu T
  let g := fun s => T * (Mean.mass Δ (tick s) * Mean.pressureSlope hu T)
  have hg : HasDerivAt g (T * (-(2 * π * Δ / 3) * Mean.pressureSlope hu T)) 0 :=
    ((mass_deriv (dimension hΔ)).mul_const _).const_mul _
  have ht : Tendsto (fun s => C*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
  have he : Tendsto (fun s => slope f 0 s - slope g 0 s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    rw [slope_def_field,slope_def_field,sub_zero,← sub_div,Real.norm_eq_abs,abs_div,
      abs_of_pos hs.1,div_le_iff₀ hs.1]
    rw [show g s - g 0 = T * ((Mean.mass Δ (tick s) - Mean.mass Δ (tick 0)) *
      Mean.pressureSlope hu T) by unfold g; ring,mul_assoc,← sq]
    exact h s hs
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hk := he.add ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hg.hasDerivWithinAt)
  simpa only [sub_add_cancel,zero_add] using hk

include hv hc in
theorem scalar_deriv (T : ℝ) :
    HasDerivWithinAt (fun s => exp (-(free hu T)) * partition hu T s)
      (-(Δ/(3*π)) * (T * deriv (free hu) T)) (Ici 0) 0 := by
  have h := partition_deriv hu hΔ T (fun _ hs => partition_bound hu hm hΔ hz hc hv hs T)
  refine (h.const_mul _).congr_deriv ?_
  rw [Mean.pressureSlope,Real.exp_neg]
  field_simp [Real.pi_pos.ne',(exp_pos (free hu T)).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
