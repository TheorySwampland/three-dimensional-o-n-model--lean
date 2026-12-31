module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Prior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Disclose the lower arc in increasing meridian coordinate, with
one fixed vertical cutoff. Endpoints of each reading interval are
handled by removing the previous frontier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

def first (q r : ℝ) := -sin r + q^2
def last (q r : ℝ) := sin r - q^2

def view (θ r q h d t : ℝ) :=
  tube (θ,r) 0 h ∪ ((tube (θ,r) (-d) h ∩ {z | q/4 < -stereo z 2}) ∩
    {z | first q r < meridianNormal θ (stereo z) ∧ meridianNormal θ (stereo z) < t})

def new (θ r q h d t u : ℝ) := view θ r q h d u \ closure (view θ r q h d t)

variable {θ r q h d t u : ℝ} {z : ℂ}

theorem view_mono (hu : t ≤ u) : view θ r q h d t ⊆ view θ r q h d u :=
  union_subset_union Subset.rfl (inter_subset_inter_right _ (fun _ hz => ⟨hz.1,hz.2.trans_le hu⟩))

theorem view_first (θ r q h d : ℝ) : view θ r q h d (first q r) = tube (θ,r) 0 h := by
  refine Subset.antisymm ?_ subset_union_left
  rintro z (hz|hz)
  · exact hz
  exact (hz.2.1.not_ge hz.2.2.le).elim

theorem view_tube (hd : 0 ≤ d) : view θ r q h d t ⊆ tube (θ,r) (-d) h :=
  union_subset ((subset_union_left : tube (θ,r) 0 h ⊆ front (θ,r) h d 0).trans (front_tube hd))
    (inter_subset_left.trans inter_subset_left)

theorem view_last (ht : θ ∈ belt) (hr : r ∈ widths)
    (hq : q ∈ Ioc 0 (1/100)) (hh : 0 ≤ h) (hd : d ∈ Ioc 0 (1/100)) (hs : 10^8*d ≤ q^2) :
    front (θ,r) h d (2*q) ⊆ view θ r q h d (last q r) := by
  rintro z (hz|hz)
  · exact .inl hz
  by_cases hi : z ∈ tube (θ,r) 0 h
  · exact .inl hi
  have hx : 2*q < -stereo z 2 := hz.2
  have hb := band_of_added ht hr hd hh hz.1 hi
  obtain ⟨hl,hu⟩ := abs_lt.mp (hb.interior hq hs hx)
  exact .inr ⟨⟨hz.1,by change q/4 < -stereo z 2; linarith only [hq.1,hx]⟩,
    by unfold first; linarith only [hl],hu⟩

structure Pass (a : Axis) (θ r q w t u h d L k : ℝ) : Prop where
  loc : Location a θ r q w t
  step : Step q w L d
  short : h ∈ Icc 0 1
  len : u ≤ t + stride q w
  mode : (t = first q r ∧ k = 0) ∨ (first q r + 10*w ≤ t ∧ k = -d)

namespace Pass

variable {a : Axis} {w L k : ℝ} (p : Pass a θ r q w t u h d L k)
include p

theorem time : d ∈ Ioc 0 (1/100) :=
  ⟨p.step.time,by linarith only [p.step.short_time]⟩

theorem speed : |k| ≤ d := by
  rcases p.mode with h|h
  · rw [h.2,abs_zero]; exact p.step.time.le
  rw [h.2,abs_neg,abs_of_pos p.step.time]

theorem added (hz : z ∈ new θ r q h d t u) :
    Band θ r d (stereo z) ∧ q/4 < -stereo z 2 ∧
      t ≤ meridianNormal θ (stereo z) ∧ meridianNormal θ (stereo z) < u := by
  have ht : z ∉ view θ r q h d t := fun he => hz.2 (subset_closure he)
  have hi : z ∉ tube (θ,r) 0 h := fun he => ht (.inl he)
  have hv := hz.1.resolve_left hi
  exact ⟨band_of_added p.loc.angle p.loc.radius p.time p.short.1 hv.1.1 hi,
    hv.1.2,le_of_not_gt (fun h => ht (.inr ⟨hv.1,hv.2.1,h⟩)),hv.2.2⟩

theorem near (hz : z ∈ new θ r q h d t u) :
    ‖stereo z-(a.old θ r).base‖ < w/100 := by
  obtain ⟨b,hx,ht,hu⟩ := p.added hz
  exact p.loc.near p.step b hx (abs_le.mpr
    ⟨by linarith only [ht,p.loc.at_site,p.loc.inc],
      by linarith only [hu,p.len,p.loc.at_site,p.loc.inc]⟩)

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
