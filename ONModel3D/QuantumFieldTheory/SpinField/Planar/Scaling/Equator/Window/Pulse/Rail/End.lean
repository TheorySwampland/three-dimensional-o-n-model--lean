module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Stage
public import UniqueCFT.Entropy.Pulse.Short.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A last change near the two shoulders is made at one fixed
dyadic width, which may depend on the period and the target depth.
Its area bound is independent of the number of repetitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Geometry.Pulse.Short
open UniqueCFT.Entropy.Pulse.Short (end_integral)

variable {L ε η T B m δ ρ x : ℝ} {i v : Rails 2 L} {J : ℕ}

/-- A residual margin is left at both endpoints of the rail. -/
structure Shoulder (δ η ρ : ℝ) (J : ℕ) : Prop where
  margin : 0 < δ
  width : 0 < ρ
  narrow : ρ ≤ η
  inside : ρ ≤ δ
  slope : (2 : ℝ) ^ (J + 1) ≤ 2 / ρ

namespace Shoulder

theorem choose (hd : 0 < δ) (he : 0 < η) (J : ℕ) :
    ∃ r : ℤ, Shoulder δ η (2 * 2 ^ r) J := by
  obtain ⟨r, hr, _⟩ := exists_mem_Ico_zpow
    (show 0 < min η (min δ (2 / (2 : ℝ) ^ (J + 1))) / 2 by positivity)
    (by norm_num : (1 : ℝ) < 2)
  have h : 2 * (2 : ℝ)^r ≤ min η (min δ (2 / (2 : ℝ) ^ (J + 1))) := by
    linarith only [hr]
  obtain ⟨hu, hl⟩ := le_min_iff.mp h
  obtain ⟨hv, hw⟩ := le_min_iff.mp hl
  refine ⟨r, hd, by positivity, hu, hv, ?_⟩
  exact (le_div_iff₀ (by positivity)).mpr ((le_div_iff₀' (by positivity)).mp hw)

def reach (B δ : ℝ) (J : ℕ) := Marks.offset B J + Layer.span J + δ

theorem reach_pos (hB : 0 < B) (hd : 0 < δ) (J : ℕ) : 0 < reach B δ J :=
  add_pos (add_pos (by unfold Marks.offset; positivity) (Layer.span_pos J)) hd

variable (b : Shoulder δ η ρ J)

def endMove (B L : ℝ) : Drop L :=
  let f := endShift L (reach B δ J) b.margin (height_pos J).le
  ⟨f, f⟩

include b in
theorem end_room (a : Repeated i T ε η m) (hv : v ≤ i) (hB : 0 < B)
    (h : ∀ y, i.g y - v.g y = a.top.paid hB (J + 1) y)
    (hx : x ∈ tsupport (b.endMove B L).top.val) :
    Room v 128 ρ 2 x := by
  have he := a.tracks.top.fraction
  have hp := b.narrow.trans a.tracks.top.slow
  have hn : ρ ^ 2 ≤ 2 * η * 2 := by
    rw [pow_two]
    linarith only [b.narrow, mul_le_of_le_one_right b.width.le hp, he]
  have hd : δ ≤ depth L x := end_closed b.margin (height_pos J).le
    (D := reach B δ J) hx
  refine a.tracks.room b.width (hp.trans one_le_two) hn (b.inside.trans hd) ?_ ?_
  · intro y z
    rw [h, h]
    exact (a.top.paid_lip hB _ y z).trans (mul_le_mul_of_nonneg_right b.slope (abs_nonneg _))
  intro p q _
  linarith only [a.tracks.gap p q, hv.1 (a.tracks.top.coord p), hv.2 (a.tracks.bottom.coord q),
    mul_nonneg he.le (sq_nonneg (p - q))]

variable {u : Pair L} (a : Repeated u.val T ε η m) (hB : 0 < B)

def finalPair (a : Repeated u.val T ε η m) (hB : 0 < B) :=
  (b.endMove B L).move (Drop.run u (a.move hB) (J + 1))

theorem finish : Clearance (b.finalPair a hB) (Drop.run u (a.move hB) (J + 1)) ρ 2 := by
  unfold finalPair
  refine ⟨Drop.le _ _, ?_, ?_⟩
  · rw [Drop.upper_diff]
    exact fun _ hx => b.end_room a (Drop.run_le u _ _) hB (fun y => (a.run hB _ y).1) hx
  · rw [Drop.lower_diff]
    intro x hx
    apply b.end_room a.swap (Rails.swap_mono (Drop.run_le u (a.move hB) _)) hB _ hx
    intro y
    change (2 - _) - (2 - _) = _
    rw [sub_sub_sub_cancel_left]
    exact (a.run hB _ y).2

theorem endpoint :
    area (b.finalPair a hB) (Drop.run u (a.move hB) (J + 1)) ≤
      2 * (2 * (24 * reach B δ J) * height J) := by
  rw [finalPair, move_area, two_mul]
  have h := end_integral (L := L) b.margin (reach_pos hB b.margin J) (height_pos J).le
  exact add_le_add h h

/-- The last interior stage covers the central part. The endpoint
move covers the rest down to twice the residual margin. -/
theorem full (z : Marks L T ε) (hB : 0 < B) (hT : T ≤ 2 * Layer.span J)
    (hx : 2 * δ ≤ depth L x) :
    height J ≤ z.paid hB (J + 1) x + (b.endMove B L).top.val x := by
  have h₀ := z.paid_nonneg hB (J + 1) x
  rcases le_total (Marks.offset B J + Layer.span J) (depth L x) with hu | hu
  · obtain ⟨hl, hr⟩ := le_depth.mp ((mul_pos two_pos b.margin).le.trans hx)
    have hz := z.near (show x ∈ Set.Icc 0 L from ⟨hl, sub_nonneg.mp hr⟩)
    rw [Marks.paid_succ, z.full hB J hu (hz.trans hT)]
    exact (le_add_of_nonneg_left (z.paid_nonneg hB J x)).trans
      (le_add_of_nonneg_right ((b.endMove B L).top.nonneg x))
  have hh : (b.endMove B L).top.val x = height J := by
    apply gate.full b.margin
    have hr := reach_pos hB b.margin J
    unfold reach at hr ⊢
    exact le_min (by linarith only [hx]) (by linarith only [hu, hr])
  rw [hh]
  exact le_add_of_nonneg_left h₀

end Shoulder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
