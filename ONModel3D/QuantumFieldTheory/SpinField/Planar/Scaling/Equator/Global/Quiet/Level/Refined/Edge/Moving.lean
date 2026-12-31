module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Four
import Mathlib.Tactic.Linarith

/-! Clip both contacts of a radial family and retain strict nesting on countably many intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set Bow.Fan
open Latitude (widths)

variable {C h : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}

def cut (C h : ℝ) (g : Chart) (X : ℝ → Set ℂ) (r : ℝ) :=
  clip (g.disk r) (g.start r) (g.finish r) (deep C h r) (shallow C h r) (X r)

def pane (C h : ℝ) (j : ℤ) := {r ∈ widths | slot C h r = j}

theorem cut_open (hX : Sheet X) {r : ℝ} (hr : r ∈ widths) :
    IsOpen (cut C h g X r) := clip_open isOpen_ball (hX.open_set r hr)

theorem cut_union :
    cut C h g (fun r => X r ∪ Y r) = fun r => cut C h g X r ∪ cut C h g Y r := by
  funext r
  exact clip_union

theorem cut_inter :
    cut C h g (fun r => X r ∩ Y r) = fun r => cut C h g X r ∩ cut C h g Y r := by
  funext r
  exact clip_inter

private theorem trim_small {R X : Set ℂ} {p : ℂ} {a b : ℝ} (hR : R ⊆ ball 0 2)
    (hX : X ⊆ ball 0 2) : trim R p a b X ⊆ ball 0 2 :=
  union_subset (union_subset (inter_subset_left.trans hX) (sdiff_subset.trans hX))
    (inter_subset_left.trans hR)

theorem cut_moving (s : Sweep C h X Y g) {Z : ℝ → Set ℂ} (hz : Sheet Z) (j : ℤ) :
    Slice.Moving (pane C h j) (cut C h g Z) := by
  refine ⟨fun _ hr => cut_open hz hr.1,?_,?_⟩
  · intro r hr
    have hd : g.disk r ⊆ ball 0 2 := by
      intro x hx
      have h := s.rim r hr.1
      rw [mem_ball]
      have hc := h.center
      rw [← dist_zero_right] at hc
      exact (dist_triangle x (g.center r) 0).trans_lt
        (by linarith only [hc,(mem_ball.mp hx),h.size.2])
    exact trim_small hd (trim_small hd (hz.bounded r hr.1))
  intro r hr t ht hrt
  have hn := s.nested r hr.1 t ht.1 hrt
  have hw := hr.2.trans ht.2.symm
  exact trim_nested (trim_nested (hz.nested r hr.1 t ht.1 hrt) hn
    (s.start r hr.1 t ht.1) hrt hw) hn (s.finish r hr.1 t ht.1) hrt hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
