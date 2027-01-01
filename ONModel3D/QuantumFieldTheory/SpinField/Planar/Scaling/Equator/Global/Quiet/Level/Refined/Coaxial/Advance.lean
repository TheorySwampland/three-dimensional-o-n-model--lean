module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Center
import Mathlib.Tactic.Linarith

/-! All supports advance in the exterior of the chord, including the angular transition. -/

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

theorem left_rule {I : Set ℝ} {f : ℝ → ℂ} (hi : I ⊆ widths)
    (ht : ∀ r ∈ I, physical θ Q r (f r) = x)
    (hx : ‖x‖ = 1) (hs : 0 ≤ -a*x 1) (hc : ‖x-near a (-a)‖ < a/10^30) :
    Rule (steep a θ g) a x I (fun r => f r ∈ stage g r b U s) := by
  have hj : |-a| = a := by rw [abs_neg,abs_of_pos h.chord.1]
  have he := tilt_score h.toPacket.valid hx hj hs h.error.2 h.view.near_left h.view.tilt_left
  refine Rule.support h.toPacket.falling he hi ?_
  intro r hr
  have hr' := hi hr
  have hf := h.left _ hr' (f r)
  dsimp only at hf
  rw [ht _ hr] at hf
  rw [(hf hc).2,h.view.first _ hr',show Q r (Stack.Portal.lift (orbit (θ,r)) (f r)) = x from
    ht r hr]
  exact local_mem _ _ _ _ _ _ _

theorem right_rule {I : Set ℝ} {f : ℝ → ℂ} (hi : I ⊆ widths)
    (ht : ∀ r ∈ I, physical θ Q r (f r) = x)
    (hx : ‖x‖ = 1) (hs : 0 ≤ a*x 1) (hc : ‖x-near a a‖ < a/10^30) :
    Rule (steep a θ g) a x I (fun r => f r ∈ stage g r b U s) := by
  have he := tilt_score h.toPacket.valid hx (abs_of_pos h.chord.1) hs h.error.2
    h.view.near_right h.view.tilt_right
  refine Rule.support h.toPacket.falling he hi ?_
  intro r hr
  have hr' := hi hr
  have hf := h.right _ hr' (f r)
  dsimp only at hf
  rw [ht _ hr] at hf
  rw [(hf hc).2,h.view.second _ hr',show Q r (Stack.Portal.lift (orbit (θ,r)) (f r)) = x from
    ht r hr]
  exact local_mem _ _ _ _ _ _ _

theorem tips {I : Set ℝ} {f : ℝ → ℂ} (hi : I ⊆ widths)
    (ht : ∀ r ∈ I, physical θ Q r (f r) = x)
    (hx : ‖x‖ = 1) (hd : ¬Regular a x) :
    Rule (steep a θ g) a x I (fun r => f r ∈ stage g r b U s) := by
  obtain ⟨j,hj,hs,hc⟩ := smaller h.toPacket.valid hx hd
  rcases le_total 0 j with he|he
  · rw [abs_of_nonneg he] at hj
    subst j
    exact h.right_rule hi ht hx hs hc
  rw [abs_of_nonpos he] at hj
  have hh : j = -a := by linarith only [hj]
  subst j
  exact h.left_rule hi ht hx hs hc

theorem stage_low (hr : r ∈ widths) (hz : z ∈ stage g r b U s) :
    Low a (steep a θ g r) (physical θ Q r z) := by
  let I : Set ℝ := {r}
  have hi : I ⊆ widths := singleton_subset_iff.mpr hr
  let f := fun _ : ℝ => z
  have ht : ∀ y ∈ I, physical θ Q y (f y) = physical θ Q r z := by intro y hy; rw [show y = r from hy]
  by_cases he : Regular a (physical θ Q r z)
  · exact (h.stages hi ht (unit ..) he).2.inside _ rfl (Stack.stage_sub _ _ _ _ _ hz)
  exact (h.tips hi ht (unit ..) he).inside _ rfl hz

theorem stage_high (hr : r ∈ widths) (hz : z ∉ stage g r b U s) :
    High a (steep a θ g r) (physical θ Q r z) := by
  let I : Set ℝ := {r}
  have hi : I ⊆ widths := singleton_subset_iff.mpr hr
  let f := fun _ : ℝ => z
  have ht : ∀ y ∈ I, physical θ Q y (f y) = physical θ Q r z := by intro y hy; rw [show y = r from hy]
  by_cases he : Regular a (physical θ Q r z)
  · exact (h.stages hi ht (unit ..) he).1.outside _ rfl (fun h => hz (.inl h))
  exact (h.tips hi ht (unit ..) he).outside _ rfl hz

theorem stage_rule {f : ℝ → ℂ}
    (ht : ∀ r ∈ widths, physical θ Q r (f r) = x)
    (hx : ‖x‖ = 1) {e : ℝ → ℝ} (he : ContinuousOn e widths)
    (hh : ∀ r ∈ widths, (f r ∈ Stack.half g r s ↔ 0 < e r) ∧
      (e r = 0 → 0 < Stack.ordinate g r (f r) → Stack.bearing g r (f r) = s)) :
    Rule (steep a θ g) a x widths (fun r => f r ∈ stage g r b U s) := by
  by_cases hd : Regular a x
  · obtain ⟨ha,hb⟩ := h.stages Subset.rfl ht hx hd
    refine (ha.gate hb ordConnected_Ioo he ?_).replace ?_
    · intro r hr h₁ h₂ hz
      have hy := Stack.active (Stack.sites h.move h.wide hr) h.active
        (show f r ∈ Stack.last g r b U \ Stack.first g r b U from ⟨h₁,h₂⟩)
      have hi := (h.positive_band hr (z := f r) ⟨h₁,h₂⟩
        (by rw [(hh r hr).2 hz hy]; exact ⟨le_rfl,h.mono⟩)).2.1
      rwa [ht r hr] at hi
    intro r hr
    exact or_congr Iff.rfl (and_congr Iff.rfl (hh r hr).1.symm)
  exact h.tips Subset.rfl ht hx hd

end Charts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
