module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Result
import Mathlib.Tactic.Linarith

/-! All the intermediate guards lie inside the last one. A hole
which is ready at the smaller radius remains usable when enlarged
up to the common upper radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Gap.Screen.Positive.Exterior (moved_box)

variable {F : Frame} {B d r u v M : ℝ} {P : Pricing F.ν B}
    {z : Site} {H : Observable} {T : Rate F.ν}

theorem Ready.extend (h : F.Ready P u) (hu : u ≤ d) (hs : 8*d ≤ 1) : F.Ready P d :=
  ⟨h.time,h.smooth,h.fine,h.room.trans hu,hs⟩

theorem Ready.resolution (h : F.Ready P u) : F.ρ + exp (-F.t) ≤ u/2 := by
  have hm : exp (-F.t) ≤ F.ρ := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.large
  linarith only [hm,h.room,mul_le_mul_of_nonneg_right P.spin.size h.smooth.le,h.smooth]

theorem Ready.segment (h : F.Ready P u) (hu : u ≤ r) (hr : r ≤ d) (hs : 8*d ≤ 1) :
    F.Corridor r d P.n := by
  have hh := h.corridor
  have ht := h.room.trans hu
  refine ⟨h.positive.trans_le hu,hr,hs,hh.large.trans (mul_le_mul_of_nonneg_right ht
    (exp_pos _).le),⟨h.smooth,by linarith only [hh.sensor.2,ht]⟩,?_⟩
  exact hh.local_size.trans (Nat.ceil_mono (by
    linarith only [mul_le_mul_of_nonneg_right ht (exp_pos F.t).le]))

theorem Clear.mono (h : F.Clear d z H M) (hr : r ≤ d) : F.Clear r z H M := by
  obtain ⟨S,hS,hs⟩ := h.region
  exact ⟨h.bounded,h.price,S,hS,Disjoint.mono_right
    (moved_box _ (Nat.mul_le_mul_left _ (inner_mono F.t hr))) hs⟩

theorem covers_margin (ht : 128 ≤ u*exp F.t) (T : Rate F.ν) :
    4096*Count.inner (exp F.t) u ≤ Count.inner (exp F.t) (T.margin*u) := by
  have he := (Count.inner_bounds ht).2.1
  have hc : (1:ℝ) ≤ T.E.c := by exact_mod_cast (by have := T.E.size; omega : 1 ≤ T.E.c)
  have hh : 4096 ≤ T.margin := by unfold Rate.margin; linarith only [hc]
  apply Nat.le_floor
  push_cast
  linarith only [he,mul_le_mul_of_nonneg_right hh (by linarith only [ht] : 0 ≤ u*exp F.t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
