module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exterior receiver is regular and the radial advance dominates its residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}

namespace Charts

variable (h : Charts E C β θ a b U u s t ε g X Y Q T V M N)
include h


theorem probe_regular (hr : r ∈ widths) (hz : z ∈ probe g r b U) :
    Regular a (physical θ Q r z) ∧ 0 < gap a (physical θ Q r z) := by
  have hv := (h.behind _ hr z hz).2.2
  have hm := abs_nonneg (Stack.ordinate g r z)
  have hg := pow_le_pow_left₀ h.chord.1.le
    (show a ≤ u + |Stack.ordinate g r z| by linarith only [hm,h.small,h.chord.1]) 2
  have hd : 0 < gap a (physical θ Q r z) := by
    linarith only [hg,hv,sq_pos_of_pos h.chord.1]
  refine ⟨?_,hd⟩
  rw [Regular,size,abs_of_pos hd]
  linarith only [hg,hv,hd,abs_nonneg (physical θ Q r z 2)]

theorem probe_band (hr : r ∈ widths) (hz : z ∈ probe g r b U) :
    Band a (steep a θ g r) (physical θ Q r z) := by
  let I : Set ℝ := {r}
  have hi : I ⊆ widths := singleton_subset_iff.mpr hr
  let f := fun _ : ℝ => z
  have ht : ∀ y ∈ I, physical θ Q y (f y) = physical θ Q r z := by intro y hy; rw [show y = r from hy]
  have hd := (h.probe_regular hr hz).1
  have he := h.shifted_rule hi ht (unit ..) hd
    (show Allowed b (-b) from .inr (.inr rfl)) (Or.inr rfl)
  exact ⟨he.inside _ rfl hz.1,(h.stages hi ht (unit ..) hd).2.outside _ rfl
    (fun hc => hz.2 (subset_closure hc))⟩

theorem probe_side (hw : w ∈ widths) (hr : r ∈ Local w) (hz : z ∈ probe g r b U) :
    layer a (back a w) (physical θ Q r z) ∧ ¬layer a (front a w) (physical θ Q r z) := by
  obtain ⟨hm,hn⟩ := h.toPacket.outside hw hr
  obtain ⟨hl,ht,_⟩ := band_pos (h.toPacket.bounded hr.1) (h.probe_band hr.1 hz)
    (h.probe_regular hr.1 hz).2 hm hn
  exact ⟨ht,hl⟩

end Charts

def lag (E b u : ℝ) := 10^65*E*b/u

theorem lag_pos (hE : 1 ≤ E) (hb : 0 < b) (hu : 0 < u) : 0 < lag E b u := by
  have he := zero_lt_one.trans_le hE
  unfold lag
  positivity

theorem lag_gain {v d y : ℝ} (hE : 1 ≤ E) (hb : 0 < b)
    (hu : 0 < u) (hy : 0 < y) (h : (u+y)^2/10^50 ≤ d) (hd : r+lag E b u ≤ v) :
    1000*E*b*y < (v-r)*d/20000 := by
  have he := zero_lt_one.trans_le hE
  have hl := lag_pos hE hb hu
  have hv : 0 ≤ v-r := by linarith only [hd,hl]
  have ht : 10^65*E*b ≤ (v-r)*u := (div_le_iff₀ hu).mp
    (show lag E b u ≤ v-r by linarith only [hd])
  have hg : u*y ≤ 10^50*d := by
    linarith only [h,mul_pos hu hy,sq_nonneg u,sq_nonneg y]
  linarith only [mul_le_mul_of_nonneg_right ht hy.le,mul_le_mul_of_nonneg_left hg hv,
    mul_pos (mul_pos he hb) hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
