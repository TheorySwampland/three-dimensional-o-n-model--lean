module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Reading

/-! # Spatial averaging at the original tensor support -/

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

open Difference (middle endPoint)
open QFTInfra.LatticeMaximalCorrelation (shift_smul shift_sum shift_comm)

def along (R : ℕ) (X : Observable) :=
  ∑ r ∈ Finset.range R, shift (middle 1 r 0) X

theorem along_smul (a : ℝ) (R : ℕ) (X : Observable) :
    along R (a • X) = a • along R X := by
  simp only [along,shift_smul,Finset.smul_sum]

theorem along_divergence (R : ℕ) (U : Column) :
    divergence (fun i => along R (U i)) = along R (divergence U) := by
  simp only [divergence,centeredStep_formula,along,shift_sum,shift_sub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg₂ (· - ·) (shift_comm ..) (shift_comm ..)

theorem middle_time (r : ℕ) : middle 1 r 0 0 = 0 := by simp [middle,endPoint,step]

theorem along_le (hν : IsFreeBoundaryState betaChi ν) (hx : Localized X) (R k : ℕ) :
    size ν k (along R X) ≤ R * size ν k X := by
  have h (r : ℕ) : Localized (shift (middle 1 r 0) X) := hx.move (middle_time r).ge
  refine (size_sum hν (s := Finset.range R) (fun r _ => h r) k).trans ?_
  have he (r : ℕ) : size ν k (shift (middle 1 r 0) X) = size ν k X :=
    size_shift hν hx (by rw [middle_time,add_zero])
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]

/-- A fixed-size support suffices for this test even if the spatial
ray is long. Its length only enters the scalar coefficient. -/
def entry (T : Stencil) : Column := fun i => shift (align T) (T.value i 1)

def weighted (T : Stencil) (R d : ℕ) : Column := ((R:ℝ) / d) • entry T

theorem entry_ready (T : Stencil) : Ready (entry T) := by
  intro i
  have h : Local (upper 0 T.base) (T.value i 1) :=
    ⟨IsBoundedObservable.of_continuous (T.value i 1).continuous,T.region,
      T.region.finite_toSet,fun x hx => T.above x hx,T.depends i 1⟩
  apply h.pull (align T + ·)
  intro x hx
  change T.base ≤ x 0 at hx
  change 0 ≤ align T 0 + x 0
  rw [align_time]
  omega

theorem weighted_ready (T : Stencil) (R d : ℕ) : Ready (weighted T R d) :=
  fun i => (entry_ready T i).smul _

theorem ray_eq (T : Stencil) (R : ℕ) :
    ray T R = fun i => along R (entry T i) := by
  funext i
  simp only [ray,along,entry,shift_shift,translate,add_comm (align T)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
