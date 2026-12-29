module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Discrete
import Mathlib.Tactic.Linarith

/-! A sufficiently distant translated digit region lies on the
prescribed side of the original lattice reflection line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open UniqueCFT.Entropy
open Scaling.Equator.Plane (place)
open Scaling.Equator.Loop.Time.Light.Plane (InBox)
open Cone.Position (offset2)

def OnSide (i : Fin 2) (b : Bool) (m : ℤ) (B : Finset Sweep.Site) : Prop :=
  ∀ x ∈ B, if b then m+1 ≤ place x i.succ else place x i.succ ≤ m-1

theorem place_coordinate (x : Sweep.Site) (i : Fin 2) : place x i.succ = x i := by
  fin_cases i <;> rfl

theorem onSide_offset {t : ℕ → ℝ} {R D : ℝ} {n : ℕ} {B : Finset Sweep.Site}
    (hB : InBox t R n B) (i : Fin 2) (b : Bool) (m : ℤ) (p : ℕ)
    (hm : |(m:ℝ)| ≤ D*Real.exp (t n)) (hp : (R+D+1)*Real.exp (t n) ≤ (p:ℝ))
    (ht : 0 ≤ t n) :
    OnSide i b m (B.map (Equiv.addLeft (offset2 i b p)).toEmbedding) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  have he : 1 ≤ Real.exp (t n) := Real.one_le_exp ht
  have hp₂ : (R+D+1)*Real.exp (t n) ≤ 2*(p:ℝ) :=
    hp.trans (by linarith only [Nat.cast_nonneg (α := ℝ) p])
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (hB x hx i)
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  have hcoord : place ((Equiv.addLeft (offset2 i b p)).toEmbedding x) i.succ =
      (if b then 2*(p:ℤ) else -(2*(p:ℤ))) + x i := by
    rw [place_coordinate]
    change (offset2 i b p + x) i = _
    simp [offset2]
  cases b
  · change place ((Equiv.addLeft (offset2 i false p)).toEmbedding x) i.succ ≤ m-1
    rw [hcoord]
    change -(2*(p:ℤ)) + x i ≤ m-1
    exact_mod_cast (show -(2*(p:ℝ)) + (x i:ℝ) ≤ (m:ℝ)-1 by
      linarith only [hx₂,hm₁,hp₂,he])
  · change m+1 ≤ place ((Equiv.addLeft (offset2 i true p)).toEmbedding x) i.succ
    rw [hcoord]
    change m+1 ≤ 2*(p:ℤ) + x i
    exact_mod_cast (show (m:ℝ)+1 ≤ 2*(p:ℝ) + (x i:ℝ) by
      linarith only [hx₁,hm₂,hp₂,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
