module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Pad

/-! All daughters of a translated cube form one translated cube. Identify its center and exact half-width at any depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Trace (window Buffered)
open Selection.Return.Local.Digit.Hole (radius ancestor ancestor_index width_radius)
open scoped Classical

variable {m n d k H N t : ℕ} {u x : Site}

def hub (m n : ℕ) (u : Site) := (width m)^n • u

def canvas (m : ℕ) (V : Finset Site) : ℕ → Finset Site
  | 0 => V
  | n+1 => region 0 m (canvas m V n)

theorem mem_canvas {V : Finset Site} :
    x ∈ canvas m V n ↔ ancestor m n x ∈ V := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [canvas,Block.mem_region,ih]
    rw [Selection.Return.Local.Digit.Hole.ancestor_add]
    rfl

theorem canvas_eq (m n t : ℕ) (u : Site) :
    canvas m (window t u) n = window (combine t (radius m n)) (hub m n u) := by
  ext x
  rw [mem_canvas,ancestor_index]
  have h := Block.mem_ball (c := 0) (L := radius m n) (v := u) (m := t) (x := x)
  simpa only [window,Block.ball,Block.center,zero_add,combine,width_radius,hub] using h.symm

theorem parent_mem :
    index 0 m x ∈ window t (hub m n u) ↔ x ∈ window (combine t m) (hub m (n+1) u) := by
  have h := Block.mem_ball (c := 0) (L := m) (v := hub m n u) (m := t) (x := x)
  simpa only [window,Block.ball,Block.center,zero_add,combine,hub,pow_succ',mul_smul] using h.symm

theorem window_le (u : Site) (h : d ≤ t) : window d u ⊆ window t u :=
  map_subset_map.mpr (Cut.box_subset h)

def expanded (m k n t : ℕ) (u : Site) := window (wider m k n t) (hub m n u)

def contracted (m k n t : ℕ) (u : Site) := window (narrower m k n t) (hub m n u)

theorem fits (hm : 1 ≤ m) (hk : 1 ≤ k) (ht : t + 4*k ≤ N) :
    expanded m k n t u ⊆ canvas m (window N u) n := by
  rw [canvas_eq]
  apply window_le
  rw [wider,combine,width_radius,mul_comm N]
  apply le_trans _ (Nat.le_add_right _ _)
  refine (add_le_add le_rfl (pad_le hm hk n)).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ ht

theorem gap (hm : 1 ≤ m) (hk : 1 ≤ k) (ht : t + 8*k ≤ H) :
    expanded m k n t u ⊆ contracted m k n H u := by
  apply window_le
  unfold wider narrower
  have h := Nat.mul_le_mul_left ((width m)^n) ht
  rw [mul_add,show 8*k = 4*k + 4*k by omega,mul_add] at h
  have hh := pad_le hm hk n
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
