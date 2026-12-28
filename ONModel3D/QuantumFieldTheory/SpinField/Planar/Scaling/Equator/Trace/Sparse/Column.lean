module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Divergence
import Mathlib.Tactic.Abel

/-! # The scalar reading as the divergence of a translated spin column -/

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
open QFTInfra.LatticeMaximalCorrelation (shift_sum)

variable (T : Stencil) (R : ℕ)

/-- Align the lower face of a stencil with the coordinate plane. -/
def align : Site := (-T.base) • axis.v

theorem align_time : align T 0 = -T.base := by simp [align,axis]

def translate (r : ℕ) : Site := align T + middle 1 r 0

theorem translate_time (r : ℕ) : translate T r 0 = -T.base := by
  simp [translate,align_time,middle,endPoint,step]

/-- The column of actual tensor entries summed along a spatial ray.
No condition relates the ray length to the time separation. -/
def ray : Column :=
  fun i => ∑ r ∈ Finset.range R, shift (translate T r) (T.value i 1)

theorem ready : Ready (ray T R) := by
  intro i
  refine Localized.sum fun r _ => ?_
  have h : Local (upper 0 T.base) (T.value i 1) :=
    ⟨IsBoundedObservable.of_continuous (T.value i 1).continuous,T.region,
      T.region.finite_toSet,fun x hx => T.above x hx,T.depends i 1⟩
  apply h.pull (translate T r + ·)
  intro x hx
  change T.base ≤ x 0 at hx
  change 0 ≤ translate T r 0 + x 0
  rw [translate_time]
  omega

def origin : Site := align T + step 0

theorem origin_time : origin T 0 = 1 - T.base := by simp [origin,align_time,step,sub_eq_add_neg,add_comm]

private theorem shifted (ν : Collision.State) (σ : SpinConfiguration 2) (x : Site) (i : Fin 3) :
    T.localValue ν x (StatisticalMechanics.shift (origin T) σ) i 1 =
      shift (origin T + x) (T.value i 1) σ - ∫ τ, T.value i 1 τ ∂ν.toMeasure := by
  rw [← shift_shift]
  rfl

theorem scalar (ν : Collision.State) :
    shift (origin T) (T.scalar ν R) = (3:ℝ) • divergence (ray T R) := by
  funext σ
  change T.scalar ν R (StatisticalMechanics.shift (origin T) σ) = _
  simp only [Stencil.scalar,Difference.primitive,Difference.flux,Difference.divergence,
    Difference.delta,Stencil.tensor,shifted,sub_sub_sub_cancel_right,neg_mul_neg,
    Pi.smul_apply,smul_eq_mul,divergence,Finset.sum_apply,centeredStep_formula,ray,shift_sum,
    shift_shift,Pi.sub_apply,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [show origin T + (middle 1 r 0 + step i) = step 0 + step i + translate T r by
    unfold origin translate; abel,
    show origin T + (middle 1 r 0 - step i) = step 0 - step i + translate T r by
    unfold origin translate; abel]

/-- Normalize a ray by the thermal displacement. -/
def column (d : ℕ) : Column := (d:ℝ)⁻¹ • ray T R

theorem column_ready (d : ℕ) : Ready (column T R d) :=
  fun i => (ready T R i).smul _

theorem scalar_eq (ν : Collision.State) (hd : 0 < d) :
    shift (origin T) (T.scalar ν R) = (3*d:ℝ) • divergence (column T R d) := by
  rw [scalar,column,divergence_smul,smul_smul,mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
