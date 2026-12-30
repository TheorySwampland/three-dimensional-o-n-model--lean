module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Window
import Mathlib.Tactic.Linarith

/-! Three simultaneous cutoffs for the hemisphere, the disappearing
strip and the change on the overlap. They give the exact difference
of the two readings at every finite stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Sphere (test valid)
open Mean (shifted_window shifted)

variable {s d Δ : ℝ}

theorem delay_compact (d s : ℝ) (n : ℕ) : HasCompactSupport ⇑(delay d s n) :=
  (Upper.cut_compact (fun x => Sphere.weight d (x+tick s)) n).comp_homeomorph
    (Homeomorph.subRight (tick s))

theorem band_compact (d s : ℝ) (n : ℕ) : HasCompactSupport ⇑(band d s n) :=
  Upper.cut_compact (fun x => Sphere.weight d x * (1 - curb n (x - tick s))) n

theorem band_mem (d s : ℝ) (n : ℕ) (x : Point 2) :
    band d s n x ∈ Icc 0 (Sphere.weight d x) := by
  rw [band_apply]
  have h := sub_nonneg.mpr (curb_le n (x - tick s))
  refine ⟨mul_nonneg (mul_nonneg (weight_pos _ _).le h) (curb_nonneg _ _),?_⟩
  exact (mul_le_of_le_one_right (mul_nonneg (weight_pos _ _).le h) (curb_le _ _)).trans
    (mul_le_of_le_one_right (weight_pos _ _).le (sub_le_self _ (curb_nonneg _ _)))

theorem cutoff_absent {x : Point 2} (hx : x ∉ future) (n : ℕ) : curb n x = 0 :=
  curb_zero ((mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.mp hx)).trans zero_le_one)

theorem band_eventually (d s : ℝ) (x : Point 2) :
    ∀ᶠ n in atTop, band d s n x = strip d s x := by
  by_cases hx : x ∈ future
  · by_cases ht : x-tick s ∈ future
    · have he : x ∉ ((fun y : Point 2 => y 0) ⁻¹' Ioc 0 s) := fun h => (before s x |>.mp ht).not_ge h.2
      filter_upwards [curb_eventually ht] with n hn
      rw [band_apply,hn,sub_self,mul_zero,zero_mul,strip,indicator_of_notMem he]
    have he : x ∈ ((fun y : Point 2 => y 0) ⁻¹' Ioc 0 s) := ⟨hx,le_of_not_gt (mt (before s x).mpr ht)⟩
    filter_upwards [curb_eventually hx] with n hn
    rw [band_apply,cutoff_absent ht,hn,sub_zero,mul_one,mul_one,strip,indicator_of_mem he]
  have he : x ∉ ((fun y : Point 2 => y 0) ⁻¹' Ioc 0 s) := fun h => hx h.1
  exact .of_forall fun n => by rw [band_apply,cutoff_absent hx,mul_zero,strip,indicator_of_notMem he]

theorem band_exhaust (Δ s : ℝ) : Exhausts Δ 1 (band (3-Δ) s) (strip (3-Δ) s) :=
  ⟨fun n => ⟨band_compact _ _ _,fun x => (band_mem _ _ n x).1⟩,
    fun n x => (band_mem _ _ n x).2.trans_eq (one_mul _).symm,
    fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (band_eventually (3-Δ) s x))⟩

theorem difference_exhaust (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    Exhausts Δ (26*s) (difference (3-Δ) s) (tail (3-Δ) s) := by
  have hd : 3-Δ ∈ Icc (0:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  refine ⟨fun n => ⟨((shifted_window (tick s) (valid _ _)).1.sub (delay_compact _ _ n)),fun x => ?_⟩,
    fun n x => ?_,fun x => ?_⟩
  · rw [difference_apply]
    exact mul_nonneg (tail_range hd hs x).1 (curb_nonneg _ _)
  · rw [difference_apply]
    exact (mul_le_of_le_one_right (tail_range hd hs x).1 (curb_le _ _)).trans (tail_range hd hs x).2
  · refine tendsto_const_nhds.congr' ?_
    by_cases hx : x-tick s ∈ future
    · filter_upwards [curb_eventually hx] with n hn
      rw [difference_apply,hn,mul_one]
    · have he : x ∉ {y : Point 2 | s < y 0} := mt (before s x).mpr hx
      exact .of_forall fun n => by
        dsimp only
        rw [difference_apply,tail,indicator_of_notMem he,zero_mul]

theorem together_exhaust (Δ : ℝ) (hs : 0 ≤ s) :
    Exhausts Δ 2 (fun n => delay (3-Δ) s n + band (3-Δ) s n)
      (future.indicator (Sphere.weight (3-Δ))) := by
  refine ⟨fun n => ⟨(delay_compact _ _ _).add (band_compact _ _ _),fun x => ?_⟩,
    fun n x => ?_,fun x => tendsto_const_nhds.congr' ?_⟩
  · rw [add_apply,delay_apply]
    exact add_nonneg (mul_nonneg (weight_pos _ _).le (curb_nonneg _ _)) (band_mem _ _ _ x).1
  · rw [add_apply,delay_apply,two_mul]
    exact add_le_add (mul_le_of_le_one_right (weight_pos _ _).le (curb_le _ _)) (band_mem _ _ _ _).2
  · by_cases hx : x-tick s ∈ future
    · have hp : x ∈ future := hs.trans_lt ((before s x).mp hx)
      filter_upwards [curb_eventually hx] with n hn
      rw [indicator_of_mem hp,add_apply,delay_apply,band_apply,hn,sub_self,mul_zero,zero_mul,
        add_zero,mul_one]
    filter_upwards [Sphere.exhaust (3-Δ) x] with n hn
    rw [add_apply,delay_apply,band_apply,cutoff_absent hx,mul_zero,zero_add,sub_zero,mul_one,← hn]
    change Sphere.cut _ n x = Sphere.weight _ x * curb n x
    rw [Sphere.cut,curb,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
