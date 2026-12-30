module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bound a clipping error by a fourth moment. When the reference
value is already in the clipping interval, clipping cannot move it
farther away. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {M x y : ℝ}

theorem clip_test {X : Type} [MeasurableSpace X] {F : X → ℝ} (hM : 0 ≤ M)
    (hF : Measurable F) : Stress.Fixed.Gap.Report.Test (fun x => clip M (F x)) M :=
  ⟨measurable_const.max (measurable_const.min hF),fun _ => clip_le hM _⟩

theorem clip_nearest (hy : |y| ≤ M) (x : ℝ) : |x - clip M x| ≤ |x-y| := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  rcases le_total M x with hx | hx
  · rw [clip,min_eq_left hx,max_eq_right (hl.trans hr),abs_of_nonneg (sub_nonneg.mpr hx)]
    exact (sub_le_sub_left hr x).trans (le_abs_self _)
  rw [clip,min_eq_right hx]
  rcases le_total x (-M) with hx' | hx'
  · rw [max_eq_left hx',abs_of_nonpos (sub_nonpos.mpr hx')]
    linarith only [hl,neg_le_abs (x-y)]
  rw [max_eq_right hx',sub_self,abs_zero]
  exact abs_nonneg _

theorem clip_loss (hy : |y| ≤ M) (x : ℝ) : loss (x - clip M x) ≤ loss (x-y) :=
  min_le_min_left _ (clip_nearest hy x)

theorem clip_distance (hM : 1 ≤ M) (hy : |y| ≤ M) (x : ℝ) :
    |clip M x - y| ≤ 2*M * loss (x-y) := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  rcases le_total 1 |x-y| with he | he
  · rw [loss,min_eq_left he,mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (clip_le hm _) hy)
  rw [loss,min_eq_right he]
  have hh := Carrier.clip_dist M x y
  rw [show clip M y = y by rw [clip,min_eq_right (abs_le.mp hy).2,max_eq_right (abs_le.mp hy).1]] at hh
  exact hh.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hM]))

theorem clip_fourth (hM : 0 < M) (x : ℝ) : |x - clip M x| ≤ |x|^4/M^3 := by
  rcases le_total |x| M with hx | hx
  · rw [clip,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1,sub_self,abs_zero]
    positivity
  apply (le_div_iff₀ (by positivity : 0 < M^3)).mpr
  have hh : |x - clip M x| ≤ |x| := by
    simpa only [sub_zero] using clip_nearest (show |(0:ℝ)| ≤ M by simpa using hM.le) x
  exact (mul_le_mul hh (pow_le_pow_left₀ hM.le hx 3) (by positivity) (abs_nonneg _)).trans_eq
    (pow_succ' |x| 3).symm

theorem clip_mean {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {F : X → ℝ} {a B : ℝ} (hM : 0 < M) (hF : Stress.Fixed.Gap.Report.Test F B)
    (hm : (∫ x, |F x|^4 ∂ρ) ≤ a*M^3) :
    (∫ x, |F x - clip M (F x)| ∂ρ) ≤ a := by
  have hb : Stress.Fixed.Gap.Report.Test (fun x => |F x|^4) (B^4) := by
    refine ⟨hF.1.abs.pow_const _,fun x => ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF.2 x) _
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((hb.integrable ρ).div_const (M^3)) (.of_forall fun _ => clip_fourth hM _)).trans ?_
  rw [integral_div]
  exact (div_le_iff₀ (by positivity : 0 < M^3)).mpr hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
