module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The physical grid, its lower corner, and the normalized
coordinate differences use one common integer radix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Set
open scoped Topology

variable {I E : Type}

def mesh (b k : ℕ) : ℝ := ((b:ℝ)^k)⁻¹

def point (b k : ℕ) (z : I → ℤ) : I → ℝ := fun i => (z i:ℝ)/(b:ℝ)^k

def snap (b k : ℕ) (y : I → ℝ) : I → ℤ := fun i => ⌊(b:ℝ)^k*y i⌋

def axis [DecidableEq I] (i : I) : I → ℤ := Pi.single i 1

section Difference

variable [DecidableEq I] [AddCommGroup E]

def strideDiff (d : ℕ) : List I → ((I → ℤ) → E) → (I → ℤ) → E
  | [], F => F
  | i :: w, F => fwdDiff (d • axis i) (strideDiff d w F)

abbrev difference (w : List I) : ((I → ℤ) → E) → (I → ℤ) → E :=
  strideDiff 1 w

def normalized [Module ℝ E] (b k : ℕ) (F : (I → ℤ) → E) (w : List I) (z : I → ℤ) : E :=
  (((b:ℝ)^k)^w.length) • difference w F z

end Difference

/-- The hypotheses of the fine-grid extension on every compact part
of the prescribed open set. The second estimate compares identical
physical sites, represented at two successive grid levels. -/
def Estimates [DecidableEq I] [Fintype I] [NormedAddCommGroup E] (b : ℕ) (U : Set (I → ℝ))
    (F : ℕ → (I → ℤ) → E) : Prop :=
  ∀ K : Set (I → ℝ), IsCompact K → K ⊆ U →
    (∀ w : List I, ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop,
      ∀ z, point b k z ∈ K →
        ‖difference w (F k) z‖ ≤ C*(k+1:ℝ)^N*(mesh b k)^w.length) ∧
    (∀ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop,
      ∀ z, point b k z ∈ K →
        ‖F (k+1) (b • z)-F k z‖ ≤ C*(mesh b k)^N)

theorem mesh_pos {b : ℕ} (hb : 0 < b) (k : ℕ) : 0 < mesh b k :=
  inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hb) _)

theorem point_dilate {b : ℕ} (hb : 0 < b) (k : ℕ) (z : I → ℤ) :
    point b (k+1) (b • z) = point b k z := by
  funext i
  have hb' : (b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  simp only [point,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,pow_succ]
  field_simp

theorem snap_point {b : ℕ} (hb : 0 < b) (k : ℕ) (z : I → ℤ) :
    snap b k (point b k z) = z := by
  funext i
  have hp : (0:ℝ) < (b:ℝ)^k := pow_pos (Nat.cast_pos.mpr hb) _
  simp only [snap,point]
  rw [show (b:ℝ)^k*((z i:ℝ)/(b:ℝ)^k) = (z i:ℝ) by field_simp, Int.floor_intCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
