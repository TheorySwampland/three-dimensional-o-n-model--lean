module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The required fine radius fits inside half the coarse
budget. This works for both the first disclosure of a large
letter and all subsequent block transitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical

variable {B s c H M M' L L' l a : ℕ}

/-- Only the upper bounds on the fine scale are needed. -/
def Ratio (B M' M L' L : ℕ) : Prop :=
  (B = 1 ∧ M' ≤ M ∧ 4*L' ≤ L) ∨ (3 ≤ B ∧ M' ≤ M ∧ 20*L' ≤ 21*L)

theorem Ratio.pad (h : Ratio B M' M L' L) : 3*L' ≤ 2*L*B := by
  rcases h with ⟨rfl,_,h⟩|⟨hb,_,h⟩
  · omega
  have := Nat.mul_le_mul_left (2*L) hb
  omega

private theorem fourth {a b : ℕ} (h : a*L' ≤ b*L) :
    a^4*L'^4 ≤ b^4*L^4 := by
  rw [← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left h _

theorem Ratio.fine (h : Ratio B M' M L' L) (ha : 8 ≤ M*L^4) :
    M'*L'^4 ≤ M*L^4/2*B := by
  have hh (u v : ℕ) (hu : M' ≤ M) (hs : u*L'^4 ≤ v*L^4) :
      u*(M'*L'^4) ≤ v*(M*L^4) := by
    rw [Nat.mul_left_comm, Nat.mul_left_comm v M]
    exact Nat.mul_le_mul hu hs
  rcases h with ⟨rfl,hm,h⟩|⟨hb,hm,h⟩
  · have hx := fourth (b := 1) (show 4*L' ≤ 1*L by omega)
    have := hh 2 1 hm (by norm_num at hx; omega)
    omega
  have hx := fourth h
  norm_num at hx
  have ha₁ := hh 4 5 hm (by omega)
  have ha₂ := Nat.mul_le_mul_left (M*L^4/2) hb
  omega

def threshold (s c : ℕ) := max 8 (4*(s*(c+1)+1))

theorem capacity (hm : threshold s c ≤ M) (hl : 1 ≤ L) : 8*L ≤ M*L^4 := by
  exact Nat.mul_le_mul ((le_max_left _ _).trans hm)
    (by simpa using Nat.pow_le_pow_right hl (show 1 ≤ 4 by decide))

theorem horizon (hm : threshold s c ≤ M) (hl : 1 ≤ L) (he : l ≤ 2*L) :
    M*L^4/2+s*(c*L^3+1)*l+l ≤ M*L^4 := by
  let H := s*(c*L^3+1)
  have hL : 1 ≤ L^3 := one_le_pow₀ hl
  have hu : H+1 ≤ (s*(c+1)+1)*L^3 := by
    have hx := Nat.mul_le_mul_left s hL
    unfold H
    linarith only [hL,hx]
  have hb : 2*(H*l+l) ≤ M*L^4 := by
    calc
      _ = 2*((H+1)*l) := by ring
      _ ≤ 2*((s*(c+1)+1)*L^3*(2*L)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hu he)
      _ = 4*(s*(c+1)+1)*L^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hm)
  change M*L^4/2+H*l+l ≤ _
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
