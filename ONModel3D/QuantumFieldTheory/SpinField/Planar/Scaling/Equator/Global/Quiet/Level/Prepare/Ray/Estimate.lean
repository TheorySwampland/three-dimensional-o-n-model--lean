module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Sector
import Mathlib.Tactic.Positivity

/-! The planar majorant controls both the distance between two trace
readings and the square exponential moment of a nonnegative reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.RayReading

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open Rigid.Special.Axis.Margin (slabTime slabTime_mass slabTime_nonneg slabTest slabTest_compact slab)
open Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff ENNReal

variable {c Δ A σ : ℝ} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ χ : Plane → ℝ} {Y Z : Lp ℝ 2 Q.toMeasure}

theorem slab_lintegral (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (m : ℕ) (p : Plane) :
    (∫⁻ t : ℝ, ‖slabTest m hs hc (event.symm (t,p))‖ₑ) = ‖ψ p‖ₑ := by
  have hi : Integrable (slabTime m) := (slabTime_continuous m).integrable_of_hasCompactSupport (slabTime_compact m)
  have hh : (∫⁻ t : ℝ, ‖slabTime m t‖ₑ) = 1 := by
    simp only [Real.eNorm_of_nonneg (slabTime_nonneg m _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (slabTime_nonneg m)),
      slabTime_mass,ENNReal.ofReal_one]
  have he (t : ℝ) : slabTest m hs hc (event.symm (t,p)) = slabTime m t * ψ p := by
    change slab m ψ (event (event.symm (t,p))) = _
    rw [event.apply_symm_apply]
    rfl
  simp only [he,eNorm_mul]
  rw [lintegral_mul_const _ (slabTime_continuous m).measurable.eNorm,hh,one_mul]

variable (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)

include hu

/-- Comparison with the planar energy of the difference of the windows. -/
theorem distance (hΔ : 0 < Δ) (hY : RayReading hm c ψ Y) (hZ : RayReading hm c χ Z) :
    ENNReal.ofReal (dist Y Z ^ 2) ≤ flat (2*Δ) (ψ - χ) := by
  obtain ⟨X,hX,hx⟩ := id hY
  obtain ⟨U,hU,hu'⟩ := id hZ
  have hl := (hY.limit hu hX.smooth hX.compact).sub (hZ.limit hu hU.smooth hU.compact)
  rw [dist_eq_norm]
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hl.norm.pow 2)) (.of_forall fun m => ?_)
  rw [Function.comp_apply,reading_sub,reading_sq]
  have he : slabTest m hX.smooth hX.compact - slabTest m hU.smooth hU.compact =
      slabTest m (hX.smooth.sub hU.smooth) (hX.compact.sub hU.compact) := by
    refine SchwartzMap.ext fun x => ?_
    change slabTime m (event x).1 * ψ (event x).2 - slabTime m (event x).1 * χ (event x).2 =
      slabTime m (event x).1 * (ψ (event x).2 - χ (event x).2)
    rw [mul_sub]
  rw [he]
  exact energy_le_flat hΔ (SchwartzMap.continuous _).measurable
    fun p => (slab_lintegral _ _ m p).le

/-- A common square exponential bound for all nonnegative plane windows
below a fixed multiple of the base. -/
theorem tame (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hY : RayReading hm c ψ Y) (hA : 0 ≤ A) (h₀ : ∀ p, 0 ≤ ψ p)
    (hψ : ∀ p, ψ p ≤ A * base (3-Δ) p) (hσ : 0 < σ) (hb : A^2 * size Δ ≤ σ^2) :
    Tame Q.toMeasure rate σ Y := by
  obtain ⟨X,hX,_⟩ := id hY
  let f (m : ℕ) := slabTest m hX.smooth hX.compact
  have hf (m) : Collision.Window (f m) :=
    ⟨slabTest_compact m _ _,fun x => mul_nonneg (slabTime_nonneg m _) (h₀ _)⟩
  have he (m) : energy Δ (f m) ≤ σ^2 := by
    refine (energy_le_size hΔ (f m).continuous.measurable hA (fun p => ?_)).trans hb
    rw [show (∫⁻ t : ℝ, ‖f m (event.symm (t,p))‖ₑ) = _ from slab_lintegral _ _ m p,
      Real.eNorm_of_nonneg (h₀ p)]
    exact ENNReal.ofReal_le_ofReal (hψ p)
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hY.limit hu hX.smooth hX.compact)).exists_seq_tendsto_ae
  refine Tame.limit (Z := fun n => value c (f (j n)))
    (fun n => window_tame hu hr hσ (hf _) (he _)) (Lp.aestronglyMeasurable Y) ?_
  filter_upwards [hj,ae_all_iff.mpr fun n => reading_ae hu (f (j n))] with w hw hw'
  exact hw.congr hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.RayReading
