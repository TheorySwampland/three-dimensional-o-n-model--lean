module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Relative sizes of the integer grid, the fine block and the two large reference cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n}

/-- The grid fits in a small power of the outer scale and leaves
the required separation even after a complete change of layer. -/
structure Board (x : Grid K n) (v : Parameters) (m M N : ℕ) : Prop where
  localize : m+1 ≤ x.H
  ratio : 128 ≤ v.d^v.c*x.H
  short : ((x.H*x.span:ℕ):ℝ) ≤ v.d^(-v.g)
  inside : x.H*x.span ≤ N
  outer : v.n = 4*N
  cover : v.d^(-(1/30:ℝ)) ≤ ((2*N:ℕ):ℝ)
  lower : v.d^(-(1/5000:ℝ)) ≤ width M
  upper : (width M:ℝ) ≤ v.d^(-(1/2500:ℝ))

namespace Board

variable (h : Board x v m M N)

include h

theorem small : m+1 ≤ N := h.localize.trans (x.reserve.trans h.inside)

theorem span : x.span ≤ N := (Nat.le_mul_of_pos_left _ x.pos).trans h.inside

theorem scaled (y : ℕ) : 128*(y:ℝ) ≤ v.d^v.c*((x.H*y:ℕ):ℝ) := by
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.ratio (Nat.cast_nonneg _)

theorem clear : (m:ℝ)+1 ≤ v.d^v.c*x.small := by
  rw [Grid.small,sq]
  refine le_trans ?_ (h.scaled x.H)
  exact_mod_cast (by have := h.localize; omega : m+1 ≤ 128*x.H)

theorem height (i : ℕ) (j : Fin (K^2+1)) :
    (x.height i j:ℝ) ≤ v.d^v.c*x.wall i j := by
  rw [Grid.height,Nat.cast_mul,Nat.cast_ofNat]
  exact h.scaled _

theorem margin (i : ℕ) (j : Fin (K^2+1)) :
    Margin v (x.edge i j + m) (x.wall i j) := by
  have h₁ := x.covers h.localize i j
  have h₂ := x.height_le i j
  refine ⟨by omega,?_,?_⟩
  · refine le_trans ?_ (h.height i j)
    exact_mod_cast (by omega : x.edge i j + m + 1 ≤ x.height i j)
  exact (Nat.cast_le.mpr ((x.top i j).trans (Nat.le_mul_of_pos_left _ x.pos))).trans h.short

theorem leap (i : ℕ) (j : Fin (K^2+1)) : Leap v M (x.height i j) (2*N) := by
  have hs : 256*((x.height i j:ℝ)+1) ≤ v.d^(-v.g) :=
    le_trans (by exact_mod_cast x.short i j) h.short
  refine ⟨h.lower,hs,x.height_pos i j,?_,by have := h.outer; omega⟩
  have hl : ((8*x.height i j:ℕ):ℝ) ≤ v.d^(-v.g) := by
    push_cast
    linarith only [hs,Nat.cast_nonneg (α := ℝ) (x.height i j)]
  rw [Nat.cast_mul]
  refine (mul_le_mul h.upper hl (Nat.cast_nonneg _) (Real.rpow_nonneg v.rates.pos.le _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.cover (Real.rpow_nonneg v.rates.pos.le _))
  rw [← Real.rpow_add v.rates.pos,← Real.rpow_add v.rates.pos]
  exact v.rates.weaker (by linarith only [v.rates.low])

end Board

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
