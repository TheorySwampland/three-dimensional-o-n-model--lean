module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale by the magnetic length. A special motion with pole
opposite the second point keeps both observations in one bounded
region even when the stereographic coordinate is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion (LengthPair Carries)
open scoped Topology
open scoped Classical

open Motion (mapped multiplier movingLength path atPoint denominator chartScale
  shiftTime roundLog unitField)

def logSize (L : ℝ) (p y : Point 2) := log (movingLength p 1 (L⁻¹ • y))

def Dilates (P : LengthPair) :=
  ∀ t : ℝ, ∀ x : Point 2, ∀ u : ℝ, Carries P (mapped t 1 x u) (multiplier t 1 x u)

def origin (L : ℝ) (p : Point 2) := log L - log (Motion.D 1 (-p))

variable {T L d : ℝ} {p x y : Point 2} {P : LengthPair}

theorem original (d T : ℝ) : Motion.Round (roundLog d (fun _ => T)) := by
  have he : roundLog d (fun _ => T) - Motion.base = fun _ => -(log T / d) := by
    funext z
    rw [Pi.sub_apply,roundLog]
    ring
  rw [Motion.Round,he]
  exact Motion.SmoothTest.const _

theorem chart_size (hL : 0 < L) (p : Point 2) :
    chartScale (origin L p) 1 (-p) = L := by
  rw [chartScale,shiftTime,origin,Real.sqrt_one,div_one,sub_add_cancel,exp_log hL]

theorem chart_at (p : Point 2) : atPoint 1 (-p) = p := by
  simp [atPoint]

theorem logLength (hT : 0 < T) (d u : ℝ) (p z : Point 2) (hz : 0 < denominator p z u) :
    logSize (T^(1/d)) (u • p) ((T^(1/d)) • path p z u) =
      roundLog d (fun _ => T) z + log (T^(1/d) / denominator p z u) := by
  have hL := rpow_pos_of_pos hT (1/d)
  have hq := quadratic_nonneg z
  have he (w : Point 2) : movingLength (u • p) 1 w = movingLength p u w := by
    simp [movingLength]
  rw [logSize,inv_smul_smul₀ hL.ne',he,Motion.movingLength_path hz,roundLog,Motion.base,
    log_div (by positivity) hz.ne',log_div hL.ne' hz.ne',log_rpow hT]
  ring

theorem shifted (hT : 0 < T) (d u : ℝ) (p : Point 2) :
    let L := T^(1/d)
    let t := origin L p
    ∀ z, 0 < multiplier t 1 (-p) u z →
      logSize L (u • p) (mapped t 1 (-p) u z) =
        roundLog d (fun _ => T) z + log (multiplier t 1 (-p) u z) := by
  intro L t z hz
  have he := Motion.denom_of_multiplier hz
  unfold t at *
  rw [chart_at] at he
  rw [mapped,multiplier,chart_size (rpow_pos_of_pos hT _),chart_at]
  exact logLength hT d u p z he

theorem whole (hT : 0 < T) (hd : 2 ≤ d) (p : Point 2) :
    Optics.Whole (Optics.intensity d (logSize (T^(1/d)) p)) := by
  have hh := Decay.optical_mapped (origin (T^(1/d)) p) zero_lt_one (-p) 1
    d hd _ _ (original d T) (shifted hT d 1 p)
  rw [one_smul] at hh
  exact hh

theorem whole_size (hL : 0 < L) (hd : 2 ≤ d) (p : Point 2) :
    Optics.Whole (Optics.intensity d (logSize L p)) := by
  have hd' : 0 < d := by linarith only [hd]
  have h := whole (rpow_pos_of_pos hL d) hd p
  rwa [one_div,rpow_rpow_inv hL.le hd'.ne'] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
