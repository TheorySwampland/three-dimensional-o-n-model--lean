module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Moving
import Mathlib.Tactic.Linarith

/-! Compare a set to its two successive cuts. Intersecting
before and after each step gives four nested changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Metric Set Real
open Latitude (widths)
open Bow.Fan (Chart)
open Edge (cut trim deep shallow)

def partialCut (w : ℝ) (g : Chart) (p : ℝ → ℂ) (S : ℝ → Set ℂ) (r : ℝ) :=
  trim (g.disk r) (p r) (deep 50000 w r) (shallow 50000 w r) (S r)

def cutJoint (w : ℝ) (g : Chart) (p : ℝ → ℂ) (S : ℝ → Set ℂ) (r : ℝ) :=
  S r ∩ partialCut w g p S r

variable {C θ β w l : ℝ} {g : Chart} {X Y S U V : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem Original.fits (h : Original X Y S) (w : ℝ) (g : Chart) :
    Fits w g X Y S S := by
  intro r hr
  exact ⟨h.sheet.open_set r hr,fun _ hx => .inl (.inl (h.boundary r hr hx)),
    inter_subset_left,subset_union_left,fun _ _ => Iff.rfl⟩

theorem Fits.circles (h : Fits w g X Y S V) (e : Setup C θ β w l g X Y) :
    ∀ r ∈ widths, Transverse.Circles (frontier (V r)) :=
  fun _ hr => (e.rim h hr).covers e.tiny.1

theorem Fits.trim (h : Fits w g X Y S V) (e : Setup C θ β w l g X Y) (hp : End g p) :
    Fits w g X Y S (partialCut w g p V) := by
  intro r hr
  have hd := e.cutters hr
  exact (h r hr).trimmed isOpen_ball
    (hp.imp (fun he => congrFun he r) (fun he => congrFun he r))
    (e.tiny.1.trans_le hd.inner) (by linarith only [hd.gap,e.tiny.1])

theorem Setup.pair (e : Setup C θ β w l g X Y) (hs : Original X Y S)
    (hv : Fits w g X Y S V) (hp : End g p) (he : Fan.Shoulder C θ w l p S g.disk) :
    Terminal.Cut 16 C θ w l (cutJoint w g p V) V ∧
      Terminal.Cut 16 C θ w l (cutJoint w g p V) (partialCut w g p V) := by
  have ht := hv.trim e hp
  have hu : Fits w g X Y S (cutJoint w g p V) :=
    fun r hr => (hv r hr).inter (ht r hr)
  have hh (r : ℝ) (hr : r ∈ widths) (x : ℂ) (hx : 3*w < dist x (p r)) :
      x ∈ partialCut w g p V r ↔ x ∈ V r := by
    have hd := e.cutters hr
    exact trim_fixed (by linarith only [hd.gap,e.tiny.1] :
      shallow 50000 w r ≤ deep 50000 w r) (hd.outer.trans_lt hx)
  constructor
  · refine e.transfer hs ⟨hp,hu,hv,fun _ _ => inter_subset_left,?_⟩ he
    rintro r hr x ⟨h₁,h₂⟩
    exact le_of_not_gt fun hm => h₂ ⟨h₁,(hh r hr x hm).mpr h₁⟩
  refine e.transfer hs ⟨hp,hu,ht,fun _ _ => inter_subset_right,?_⟩ he
  rintro r hr x ⟨h₁,h₂⟩
  exact le_of_not_gt fun hm => h₂ ⟨(hh r hr x hm).mp h₁,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
