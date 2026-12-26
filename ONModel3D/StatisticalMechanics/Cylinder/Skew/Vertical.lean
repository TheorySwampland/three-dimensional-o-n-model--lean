module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Diagonal
import Mathlib.Tactic

/-! The remaining period is read by an ordinary symmetric transfer. Even powers suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

def slice (k l b : ℕ) : Grid P k l b × Grid P k l b ≃ (Fin b → Pair P k l) where
  toFun p z := (fun i j => p.1 i j z, fun i j => p.2 i j z)
  invFun σ := (fun i j z => (σ z).1 i j, fun i j z => (σ z).2 i j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_slice (f : Fin k → Fin l → Fin b → ℝ) :
    (∏ i, ∏ j, ∏ z, f i j z) = ∏ z, ∏ i, ∏ j, f i j z := by
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin b)))]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_comm

theorem layer_prod [NeZero b] (f a : Fin b → ℝ) :
    (∏ z, f z * f (z+1) * (a z)^2) = (∏ z, f z * a z) ^ 2 := by
  simp only [Finset.prod_mul_distrib, prod_shift f, Finset.prod_pow]
  ring

variable (w : P → ℝ) (J : P → P → ℝ)

def plane [NeZero k] [NeZero l] (p : Pair P k l) : ℝ :=
  ∏ i, ∏ j, w (p.1 i j) * w (p.2 i j) *
    link J (p.1 i j) (p.1 i (j+1)) (p.2 i j) *
    link J (p.1 (i+1) j) (p.1 (i+1) (j+1)) (p.2 i j)

def join (p q : Pair P k l) : ℝ :=
  ∏ i, ∏ j, J (p.1 i j) (q.1 i j) * J (p.2 i j) (q.2 i j)

def T (k l : ℕ) [NeZero k] [NeZero l] : Matrix (Pair P k l) (Pair P k l) ℝ :=
  Matrix.of fun p q => plane w J p * plane w J q * join J p q ^ 2

theorem T_symm (k l : ℕ) [NeZero k] [NeZero l] (hJ : ∀ x y, J x y = J y x) :
    (T w J k l)ᵀ = T w J k l := by
  ext p q
  change plane w J q * plane w J p * join J q p ^ 2 = _
  rw [mul_comm (plane w J q), show join J q p = join J p q by simp only [join, hJ]]
  rfl

theorem plane_cell [NeZero k] [NeZero l] [NeZero b] (p : Grid P k l b × Grid P k l b)
    (z : Fin b) :
    (∏ i, ∏ j, cell w J p.1 p.2 i j z) = plane w J (slice k l b p z) *
      join J (slice k l b p z) (slice k l b p (z+1)) := by
  simp only [cell, plane, join, slice, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  ring

theorem ordinary [Fintype P] [DecidableEq P] (k l b : ℕ) [NeZero k] [NeZero l] [NeZero b] :
    Z w J k l b = ((T w J k l)^b).trace := by
  rw [Z, Diagonal.trace_power]
  refine Fintype.sum_equiv (slice k l b) _ _ fun p => ?_
  rw [prod_slice]
  simp only [plane_cell, T, Matrix.of_apply]
  exact (layer_prod (fun z => plane w J (slice k l b p z))
    (fun z => join J (slice k l b p z) (slice k l b p (z+1)))).symm

theorem third [Fintype P] [NeZero b] [NeZero r] (k l : ℕ) [NeZero k] [NeZero l]
    (hJ : ∀ x y, J x y = J y x) (hr : r ≤ b) (her : Even r) (heb : Even b) :
    Z w J k l b ^ r ≤ Z w J k l r ^ b := by
  classical
  rw [ordinary, ordinary]
  exact trace_even_le (T_symm w J k l hJ) (NeZero.pos r) hr her heb

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
