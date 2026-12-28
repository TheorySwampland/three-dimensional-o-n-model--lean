module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Seminorm
import Mathlib.Tactic.Linarith

/-! # Time displacement and the signed difference of mirror readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}

def delay (l : ℕ) (X : Observable) := shift ((l:ℤ) • axis.v) X

theorem Localized.delay (hx : Localized X) (l : ℕ) : Localized (delay l X) := by
  apply hx.move
  simp [axis]

theorem cross_delay (ν : Collision.State) (k l : ℕ) (X Y : Observable) :
    cross ν k X (delay (2*l) Y) = cross ν (k+l) X Y := by
  change ProbabilityTheory.covariance X
    (axis.reflect (0 - ↑(2*k:ℕ)) (shift ((↑(2*l:ℕ):ℤ) • axis.v) Y)) ν.toMeasure = _
  rw [Normal.reflect_normal,show 0 - (↑(2*k:ℕ):ℤ) - ↑(2*l:ℕ) = 0 - ↑(2*(k+l):ℕ) by omega]
  rfl

theorem cross_self (ν : Collision.State) (k : ℕ) (X : Observable) :
    cross ν k X X = axis.reflectedCov ν.toMeasure (0 - ↑(2*k:ℕ)) X := rfl

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem shift_level {F : Observable} (hF : MemLp F 2 ν.toMeasure) {u : Site}
    {z t : ℤ} (he : z - 2 * u 0 = t) :
    axis.reflectedCov ν.toMeasure z (shift u F) = axis.reflectedCov ν.toMeasure t F := by
  rw [Normal.reflectedCov_shift _ (Threshold.reflected hν).1 z u hF,axis,Normal.axis_ht,he]

theorem size_shift (hx : Localized X) {u : Site}
    (he : (k:ℤ) + u 0 = l) : size ν k (shift u X) = size ν l X := by
  rw [size,size,cross_self,cross_self]
  apply congrArg Real.sqrt
  apply shift_level hν (hx.mem ν)
  omega

theorem size_delay (hx : Localized X) (k l : ℕ) :
    size ν k (delay l X) = size ν (k+l) X :=
  size_shift hν hx (u := (l:ℤ) • axis.v) (by simp [axis])

/-- The cost of replacing a reading by the next delayed one is paid
by the drop in reflected square plus a single signed cross term. -/
theorem delay_loss (hx : Localized X) (hy : Localized Y) (k : ℕ) :
    size ν k (X - delay (2*k) Y)^2 ≤
      (size ν k X^2 - size ν (2*k) Y^2) +
        2 * (size ν (2*k) Y^2 - cross ν (2*k) X Y) := by
  rw [size_sub_sq hν hx (hy.delay _),size_delay hν hy,cross_delay,← two_mul k]
  have he := pow_le_pow_left₀ (size_nonneg ..)
    (size_anti hν hy (show 2*k ≤ k + 2*k by omega)) 2
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
