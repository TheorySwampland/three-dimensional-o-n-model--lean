module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a split the inside pays up to its own diameter and the outside up to the fixed cutoff. An extra wide mark has no gap charge because the selected leg was already present. -/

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

open Real (log)
open Start.Contact (fixed)

theorem split_gap {z : Point 2} (hd : 0 < d) (hd' : d ≤ 2) (hD : d ≤ D)
    (hi : ∀ i, radius ((v.2 i).center-z) ≤ d/4)
    (ho : ∀ i, (u.2 i).first ≤ d → 4*d ≤ radius ((u.2 i).center-z))
    (hv : Below K v w) (hu : Below K u w) :
    gaps v.2 D + gaps u.2 2 ≤ gaps w.2 2 + 8*unitVolume*log (D/d) := by
  have h := omega_split (z := centers v) (s := units v) (z' := centers u) (s' := units u)
    (fun i => (v.2 i).first_pos) (fun i => (u.2 i).first_pos) hd hi ho hd' hD
  have ht : ∀ i, 0 < Sum.elim (units v) (units u) i :=
    Sum.rec (fun i => (v.2 i).first_pos) (fun i => (u.2 i).first_pos)
  refine h.trans (add_le_add ?_ le_rfl)
  refine omega_dom (z' := centers w) (fun i => ?_) ht (fun i => (w.2 i).first_pos) 2
  cases i with
  | inl i =>
    obtain ⟨j,hj⟩ := hv i
    exact ⟨j,hj.center.symm,hj.first⟩
  | inr i =>
    obtain ⟨j,hj⟩ := hu i
    exact ⟨j,hj.center.symm,hj.first⟩

theorem pad_gap (h : Divide F.ratio.val s d v u w) (hs : 8*s.2.val ≤ 2) :
    gaps (pad v (wide s)).2 (breadth F.ratio.val (pad v (wide s)).2) +
      gaps (pad u (wide s)).2 2 ≤ gaps w.2 2 + 8*unitVolume*log 32 := by
  have hp : 0 < s.2.val := s.2.property
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h.low
  have he : d ≤ 8*s.2.val := by linarith only [h.high,hp]
  have hv := wide_breadth F.ratio.val s
    (fun i => (h.inner i).trans (by linarith only [h.high] : d/4 ≤ s.2.val)) h.last
  have hi (i : Fin (pad v (wide s)).1) :
      radius (((pad v (wide s)).2 i).center-s.1) ≤ d/4 := by
    cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using h.inner i
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact (radial_zero s.1).le.trans (by positivity)
  have ho (i : Fin (pad u (wide s)).1) :
      ((pad u (wide s)).2 i).first ≤ d → 4*d ≤ radius (((pad u (wide s)).2 i).center-s.1) := by
    cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using h.outer i
    | right i =>
      simp only [pad,join,Fin.append_right]
      intro hx
      change 8*s.2.val ≤ d at hx
      linarith only [hx,h.high,hp]
  obtain ⟨j,hc,hf,_⟩ := h.selected
  have hh := split_gap hd (he.trans hs) he hi ho (h.small.pad (wide s)) (h.large.pad (wide s))
  have hz : gaps (pad w (wide s)).2 2 ≤ gaps w.2 2 := by
    refine omega_dom (fun i => ?_) (fun _ => Item.first_pos _) (fun _ => Item.first_pos _) 2
    cases i using Fin.addCases with
    | left i =>
      simp only [pad,join,Fin.append_left]
      exact ⟨i,rfl,le_rfl⟩
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact ⟨j,hc,hf.trans (by linarith only [hp] : s.2.val ≤ 8*s.2.val)⟩
  have hk := Real.log_le_log (show 0 < 8*s.2.val/d by positivity)
    (show 8*s.2.val/d ≤ 32 from (div_le_iff₀ hd).mpr (by linarith only [h.low]))
  refine (add_le_add (omega_mono (fun _ => Item.first_pos _) hv) le_rfl).trans (hh.trans ?_)
  exact add_le_add hz (mul_le_mul_of_nonneg_left hk (mul_nonneg (by norm_num) unitVolume_pos.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
