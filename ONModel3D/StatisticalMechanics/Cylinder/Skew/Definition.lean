module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Ring
import Mathlib.Tactic

/-! Two colors in the face-diagonal cell. Each white site meets black sites at four corners,
which treats the two diagonal periods symmetrically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

abbrev Row (P : Type) (l b : ℕ) := Fin l → Fin b → P
abbrev Grid (P : Type) (k l b : ℕ) := Fin k → Row P l b
abbrev Pair (P : Type) (k l : ℕ) := Row P k l × Row P k l

variable (w : P → ℝ) (J : P → P → ℝ)

/-- The two bond factors in a diagonal half-step. Each bond factor is the square root
of the physical edge weight. -/
def link (x x' y : P) := J x y * J x' y

def cell [NeZero k] [NeZero l] [NeZero b] (s t : Grid P k l b) (i : Fin k) (j : Fin l)
    (z : Fin b) :=
  (w (s i j z) * J (s i j z) (s i j (z+1))) *
  (w (t i j z) * J (t i j z) (t i j (z+1))) *
  link J (s i j z) (s i (j+1) z) (t i j z) *
  link J (s (i+1) j z) (s (i+1) (j+1) z) (t i j z)

/-- The partition with two spins per cell and periods k, l, b. -/
def Z [Fintype P] (k l b : ℕ) [NeZero k] [NeZero l] [NeZero b] :=
  ∑ p : Grid P k l b × Grid P k l b, (∏ i, ∏ j, ∏ z, cell w J p.1 p.2 i j z) ^ 2

theorem Z_nonneg [Fintype P] (k l b : ℕ) [NeZero k] [NeZero l] [NeZero b] :
    0 ≤ Z w J k l b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def swap (k l b : ℕ) : Grid P k l b ≃ Grid P l k b where
  toFun s j i z := s i j z
  invFun s i j z := s j i z
  left_inv _ := rfl
  right_inv _ := rfl

theorem Z_swap [Fintype P] (k l b : ℕ) [NeZero k] [NeZero l] [NeZero b] :
    Z w J k l b = Z w J l k b := by
  refine Fintype.sum_equiv (Equiv.prodCongr (swap k l b) (swap k l b)) _ _ fun p => ?_
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin k)))]
  refine congrArg (· ^ 2) (Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun z _ => ?_)
  simp only [cell, link, Equiv.prodCongr_apply, swap, Equiv.coe_fn_mk, Prod.map]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
