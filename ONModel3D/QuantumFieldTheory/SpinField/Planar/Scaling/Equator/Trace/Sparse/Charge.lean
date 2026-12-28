module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Gradient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A signed two-scale estimate for one tensor component -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}

def slope (ν : Collision.State) (d : ℕ) (i : Fin 3) (X : Observable) :=
  (d:ℝ) * size ν (2 * gap d) (incr (Difference.step i) X)

def fee (ν : Collision.State) (d : ℕ) (X Y : Observable) :=
  size ν (gap (2*d)) Y^2 - cross ν (gap (2*d)) X Y

theorem slope_nonneg (ν : Collision.State) (d : ℕ) (i : Fin 3) (X : Observable) :
    0 ≤ slope ν d i X := mul_nonneg (Nat.cast_nonneg _) (size_nonneg ..)

private theorem separate (i : Fin 3) (k : ℕ) (X Y : Observable) :
    incr (Difference.step i) X = incr (Difference.step i) (X - delay k Y) +
      delay k (incr (Difference.step i) Y) := by
  rw [delay,delay,shift_incr,incr,incr,incr,shift_sub]
  abel

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem slope_next (hx : Localized X) (hy : Localized Y) (i : Fin 3) (hd : 0 < d) :
    slope ν d i X ≤ size ν (gap d) (X - delay (2 * gap d) Y) + slope ν (2*d) i Y / 2 := by
  have hd' := hx.sub (hy.delay (2 * gap d))
  have hs := size_add hν (hd'.step i) ((hy.step i).delay (2*gap d)) (2*gap d)
  rw [size_delay hν (hy.step i),← two_mul] at hs
  unfold slope
  rw [separate i (2*gap d) X Y,gap_double,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)).trans ?_
  rw [mul_add]
  exact add_le_add (gradient hν hd' i hd) (le_of_eq (by ring))

theorem slope_sq (hx : Localized X) (hy : Localized Y) (i : Fin 3) (hd : 0 < d) :
    (slope ν d i X)^2 ≤
      2 * (size ν (gap d) X^2 - size ν (gap (2*d)) Y^2 + 2 * fee ν d X Y) +
        (slope ν (2*d) i Y)^2 / 2 := by
  have hs := pow_le_pow_left₀ (slope_nonneg ..) (slope_next hν hx hy i hd) 2
  have he := delay_loss hν hx hy (gap d)
  rw [fee,gap_double]
  have hh := sq_nonneg (size ν (gap d) (X - delay (2 * gap d) Y) - slope ν (2*d) i Y / 2)
  exact hs.trans (by nlinarith only [he,hh])

def reserve (ν : Collision.State) (d : ℕ) (i : Fin 3) (X : Observable) :=
  4 * size ν (gap d) X^2 - (slope ν d i X)^2

theorem reserve_nonneg (hx : Localized X) (i : Fin 3) (hd : 0 < d) :
    0 ≤ reserve ν d i X := by
  have h : slope ν d i X ≤ size ν (gap d) X := gradient hν hx i hd
  unfold reserve
  linarith only [sq_nonneg (size ν (gap d) X),pow_le_pow_left₀ (slope_nonneg ..) h 2]

theorem spend (hx : Localized X) (hy : Localized Y) (i : Fin 3) (hd : 0 < d) :
    (slope ν d i X)^2 + reserve ν (2*d) i Y ≤ reserve ν d i X + 8 * fee ν d X Y := by
  unfold reserve
  linarith only [slope_sq hν hx hy i hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
