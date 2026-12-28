module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

/-! # A single mirror reading of the truncated spin stencil -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

/-- Resonant lattice radii used for comparing two consecutive scales. -/
def index (d : ℕ) : ℕ := 4 * gap d - 1

theorem index_succ (hd : 0 < d) : index d + 1 = 4 * gap d := by
  have := gap_ge d
  unfold index
  omega

theorem index_multiple (m : ℕ) (hm : 0 < m) (n : ℕ) :
    multiple (index m) n = index (m*(n+1)) := by
  rw [multiple,index_succ hm,index,gap,gap]
  simp only [mul_assoc]

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem square_column (T : Stencil) (R : ℕ) (hd : 0 < d) :
    (T.mirror ν R).trace.square (index d + 1) =
      ((3*d:ℝ) * size ν (2 * gap d) (divergence (column T R d)))^2 := by
  have hz : size ν (2 * gap d) (shift (origin T) (T.scalar ν R)) =
      (3*d:ℝ) * size ν (2 * gap d) (divergence (column T R d)) := by
    rw [scalar_eq T R ν hd,size_smul,abs_of_nonneg (by positivity)]
  have hx : Localized (shift (origin T) (T.scalar ν R)) := by
    rw [scalar_eq T R ν hd]
    exact (column_ready T R d).local_divergence.smul _
  rw [← hz,size_sq hν hx,cross_self]
  change axis.reflectedCov ν.toMeasure (2*(T.base-1) - ↑(index d + 1)) (T.scalar ν R) = _
  symm
  apply shift_level hν (T.mirror ν R).trace.regular.memLp
  rw [origin_time,index_succ hd]
  omega

theorem column_le (T : Stencil) (R : ℕ) (hd : 0 < d) {U : Column}
    (hu : Ready U) (he : divergence (column T R d) = divergence U) :
    (T.mirror ν R).trace.square (index d + 1) ≤
      108 * ∑ i, slope ν d i (U i)^2 := by
  rw [square_column hν T R hd,he]
  exact divergence_sq hν hu _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
