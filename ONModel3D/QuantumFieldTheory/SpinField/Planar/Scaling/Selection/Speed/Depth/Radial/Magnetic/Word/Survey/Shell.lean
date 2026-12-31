module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Radix
import Mathlib.Data.Nat.Log

/-! Stop the reporting tree at the last full layer inside the
prescribed aperture. Its translated annulus is centered at the actual
mother cell of the marked site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Finset
open Signal (Mark)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local.Digit.Hole (ancestor)
open scoped Classical

def stop (m g H d : ℕ) := Nat.log (width m) (d/(g*H)) - 1

def ring (u : Site) (H : ℕ) : Finset Site :=
  (box H \ box (H/2)).image (u + ·)

def shell (m g H : ℕ) (a : Signal.Mark) : ℕ × Finset Site :=
  let n := stop m g H a.2.1
  (n,ring (ancestor m (n+1) a.1) H)

def thickness (k j : ℕ) := (max 1 j)^k

theorem dimensions {m g H d : ℕ} (hb : 1 < width m) (hg : 0 < g) (hh : 0 < H)
    (hd : width m * (g*H) ≤ d) :
    let n := stop m g H d
    width m ^ (n+1) * (g*H) ≤ d ∧ d < width m ^ (n+1+1) * (g*H) := by
  have hp := Nat.mul_pos hg hh
  have h₁ := (Nat.le_div_iff_mul_le hp).mpr hd
  have h₂ := Nat.lt_pow_succ_log_self hb (d/(g*H))
  have h₃ : 1 ≤ Nat.log (width m) (d/(g*H)) := by
    by_contra! he
    rw [show Nat.log (width m) (d/(g*H)) = 0 by omega,pow_one] at h₂
    exact h₂.not_ge h₁
  dsimp only [stop]
  rw [Nat.sub_add_cancel h₃]
  exact ⟨(Nat.le_div_iff_mul_le hp).mp
    (Nat.pow_log_le_self _ ((Nat.zero_lt_of_lt hb).trans_le h₁).ne'),
    (Nat.div_lt_iff_lt_mul hp).mp h₂⟩

theorem ring_mem (u y : Site) (H : ℕ) :
    y ∈ ring u H ↔ y - u ∈ box H ∧ y - u ∉ box (H/2) := by
  rw [ring,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [add_sub_cancel_left]
    exact mem_sdiff.mp hx
  exact fun h => ⟨y-u,mem_sdiff.mpr h,by rw [add_comm,sub_add_cancel]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
