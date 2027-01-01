module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a rescaled aperture the magnetic hole, discrete guard and
unnormalized observable all agree exactly with the original ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit

open Real Set Stress.Fixed Critical MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ}


variable {R : ℝ}
theorem difference (F : Frame) (B : ℝ) (f g : Point 2 → ℝ) :
    pull F B (f-g) = pull F B f - pull F B g := by
  funext x
  exact mul_sub ..

theorem blank (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (z : Site) (u : ℝ) :
    (frame F B).blank (u/B) z (pull F B f) = pull F B (F.blank u z f) := by
  rw [Frame.blank,Frame.blank,removed h,← difference]

theorem band (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (z : Site) (u v : ℝ) :
    (frame F B).band u v z (pull F B f) = pull F B (F.band (B*u) (B*v) z f) := by
  rw [Frame.band,Frame.band,difference,← blank h,← blank h,mul_div_cancel_left₀ _ h.ne',
    mul_div_cancel_left₀ _ h.ne']

theorem truncated (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (z : Site) (u : ℝ) :
    (frame F B).removed u z (pull F B f) = pull F B (F.removed (B*u) z f) := by
  rw [← removed h,mul_div_cancel_left₀ _ h.ne']

theorem outer (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (z : Site) (R : ℝ) :
    Source.Tail.Outer.field (frame F B) (R/B) z (pull F B f) =
      pull F B (Source.Tail.Outer.field F R z f) := by
  unfold Source.Tail.Outer.field Source.Tail.Outer.hole
  rw [div_right_comm,blank h]

theorem index (h : 0 < B) (F : Frame) (R : ℝ) :
    Source.Tail.Outer.index (frame F B) (R/B) = Source.Tail.Outer.index F R := by
  unfold Source.Tail.Outer.index Source.Tail.Outer.hole Count.inner
  rw [time h]
  congr 1
  field_simp

theorem raw (h : 0 < B) (F : Frame) (f : Point 2 → ℝ) (X : Observable) :
    Source.Expansion.raw (frame F B) (pull F B f) X = Source.Expansion.raw F f X := by
  unfold Source.Expansion.raw
  rw [weight h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit
end
