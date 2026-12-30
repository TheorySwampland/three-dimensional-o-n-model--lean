module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Window
import Mathlib.Tactic.Positivity

/-! Enlarging a smooth source hole removes a nonnegative annular
source, bounded by the original field and zero on the smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open MeasureTheory Set Real
open QFTInfra.Foundation (Point radius)

variable {F : Frame} {B u v : ℝ} {f g : Point 2 → ℝ}

theorem cut_mono (hu : 0 < u) (h : u ≤ v) (x : Point 2) : cut u x ≤ cut v x := by
  refine smoothTransition.monotone (sub_le_sub_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_) _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h 2) (by norm_num)

theorem CompactSource.sub (hf : CompactSource f) (hg : CompactSource g) : CompactSource (f-g) :=
  ⟨hf.integrable.sub hg.integrable,hf.compact.sub hg.compact⟩

theorem CompactSource.removed (hf : CompactSource f) (F : Frame) (u : ℝ) (z : Site) :
    CompactSource (F.removed u z f) := by
  let w (x : Point 2) := cut u (x-F.position z)
  have hc : Continuous w := (cut_smooth _).continuous.comp (continuous_id.sub continuous_const)
  have hb (x : Point 2) : ‖w x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ w x from (cut_mem _ _).1)]
    exact (cut_mem _ _).2
  exact ⟨hf.integrable.mul_bdd hc.aestronglyMeasurable (.of_forall hb),
    show HasCompactSupport (f*w) from hf.compact.mul_right⟩

namespace Frame

def blank (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ) := f - F.removed u z f

def band (F : Frame) (u v : ℝ) (z : Site) (f : Point 2 → ℝ) :=
  F.blank u z f - F.blank v z f

theorem blank_le (hf : 0 ≤ f) (F : Frame) (u : ℝ) (z : Site) : F.blank u z f ≤ f :=
  sub_le_self _ fun x => mul_nonneg (hf x) (cut_mem _ _).1

theorem blank_anti (hf : 0 ≤ f) (F : Frame) (z : Site) (hu : 0 < u) (h : u ≤ v) :
    F.blank v z f ≤ F.blank u z f :=
  sub_le_sub_left (fun x => mul_le_mul_of_nonneg_left (cut_mono hu h _) (hf x)) _

theorem band_zero {x : Point 2} {z : Site} (hu : 0 < u) (h : u ≤ v)
    (hx : dist x (F.position z) ≤ u ∨ 4*v ≤ dist x (F.position z)) :
    F.band u v z f x = 0 := by
  have hv := hu.trans_le h
  rw [dist_eq_norm] at hx
  rcases hx with hx | hx
  · simp only [band,blank,Pi.sub_apply,removed,cut_one hu hx,cut_one hv (hx.trans h),sub_self]
  simp only [band,blank,Pi.sub_apply,removed,cut_zero hv hx,
    cut_zero hu ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans hx),sub_self]

end Frame

theorem PositiveSource.blank (hf : PositiveSource f B) (F : Frame) (u : ℝ) (z : Site) :
    PositiveSource (F.blank u z f) B := by
  refine ⟨hf.toCompactSource.sub (hf.toCompactSource.removed F u z),fun x =>
    ⟨sub_nonneg.mpr ?_,(Frame.blank_le hf.nonneg F u z x).trans (hf.range x).2⟩⟩
  exact mul_le_of_le_one_right (hf.range x).1 (cut_mem _ _).2

theorem PositiveSource.band (hf : PositiveSource f B) (F : Frame) (z : Site)
    (hu : 0 < u) (h : u ≤ v) : PositiveSource (F.band u v z f) B := by
  have hx := hf.blank F u z
  have hy := hf.blank F v z
  exact ⟨hx.toCompactSource.sub hy.toCompactSource,fun x =>
    ⟨sub_nonneg.mpr (Frame.blank_anti hf.nonneg F z hu h x),
      (sub_le_self _ (hy.range x).1).trans (hx.range x).2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
