module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At every blocked step the selected mark admits the same localization and pays for all its children. Either the insertion stays with the exterior sites or it can be registered at the unique site of the inner piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

namespace SiteOpen

variable (h : SiteOpen F K b r X (n+1) w q) (hf : Fit F)
    (hm : tag (w,q) ∈ F.blocked)

local notation "p" => tag (w,q)
local notation "g" => F.gate p

include h hm

theorem opening : Opening F K (Opens F K n) (w,q) := by
  have hv := h.opens
  rw [Opens,ite_eq_left hm] at hv
  exact hv

include hf

theorem cut :
    ∃ k a, Room.Cut F.protect F.ratio.val w g k a ∧ MeetsBand F.protect F.ratio.val k g q := by
  obtain ⟨h₁,h₂⟩ := blocked_at hm
  obtain ⟨a,hc⟩ := cut_at hf h.buffer.legal h₁
  exact ⟨_,a,hc,h₂⟩

theorem gate_le : 8*q.2.val ≤ (g).2.val := by
  obtain ⟨_,_,hc,ht⟩ := h.cut hf hm
  exact h.buffer.gate hc ht

theorem drop : SiteOpen F K b r X n (F.dropped p).1 q := by
  obtain ⟨_,_,hc,_⟩ := h.cut hf hm
  exact ⟨h.registered.drop hf hc,(h.opening hm).dropNext,h.buffer.drop hc⟩

variable (hp : Slot.Placement F (1/3))
include hp

theorem outer (ho : (g).2.val ≤ radius (q.1-(g).1)) (i : Fin F.ends.count) :
    SiteOpen F K b r X n (F.closed i false p) q := by
  obtain ⟨_,_,hc,ht⟩ := h.cut hf hm
  have hh : p ∈ F.interiorᶜ := not_lt.mpr ho
  exact ⟨h.registered.outer hf hp hc i,(h.opening hm).splitNext i false hh,
    h.buffer.close_right hc hf ht ho i⟩

theorem inner (hi : radius (q.1-(g).1) < (g).2.val) :
    ∃ x ∈ X, Kept F b r x g ∧ Kept F b r x q ∧
      ∀ i, SiteOpen F K b r {x} n (F.closed i true p) q := by
  obtain ⟨_,_,hc,ht⟩ := h.cut hf hm
  obtain ⟨x,hx,hs,hq,hv⟩ := h.registered.inner hf hp hc (h.gate_le hf hm) hi
  exact ⟨x,hx,hs,hq,fun i => ⟨hv i,(h.opening hm).splitNext i true hi,
    h.buffer.close_left hc hf ht hi i⟩⟩

end SiteOpen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
