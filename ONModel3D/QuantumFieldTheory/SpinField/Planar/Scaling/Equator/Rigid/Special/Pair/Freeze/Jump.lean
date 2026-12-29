module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Step

/-! The jump at distance `r` probes the divergence of an observable
supported at any larger radius `q` with `8*q ≤ s`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox central cost cost_pos divergence)
open Selection.Observation.Estimate.Discrete (Raw)
open QFTInfra.LatticeMaximalCorrelation (incr)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r s : ℕ} {X Y : Observable}
    {U : Raw} {B : ℝ}

private theorem compare_norm (hν : IsFreeBoundaryState betaChi ν)
    (hX : InBox ν s X) (hY : InBox ν s Y) :
    |mirror ν X s - mirror ν Y s| ≤ mirror ν (X-Y) s := by
  rw [abs_le]
  constructor
  · have h := Displacement.sub_le hν hX (hX.sub hY)
    rw [sub_sub_cancel] at h
    linarith
  have h := Displacement.add_le hν (hX.sub hY) hY
  rw [sub_add_cancel] at h
  linarith

theorem long_error (hν : IsFreeBoundaryState betaChi ν)
    (hU : ∀ i j, InBox ν q (fun σ => U σ i j)) (hr : 0 < r) (hq : r ≤ q) (hs : 8*q ≤ s)
    (hB : ∀ i j, mirror ν (fun σ => U σ i j) (s/2) ≤ B) (j : Fin 3) :
    |mirror ν (jump U j r) s - (r:ℝ) * mirror ν (divergence U j) s| ≤
      6*cost*((r:ℝ)/s)^2 * B := by
  let X (i : Fin 3) : Observable := fun σ => U σ i j
  have hi (i : Fin 3) : InBox ν s (incr (stride r i) (X i)) :=
    (((hU i j).move hν (stride_mem r i)).enlarge (by omega)).sub
      ((hU i j).enlarge (by omega))
  have hl : InBox ν s (jump U j r) := InBox.sum fun i _ => hi i
  have hd (i : Fin 3) : InBox ν s (central i (X i)) :=
    ((hU i j).central hν i).enlarge (by omega)
  have hv : InBox ν s (divergence U j) := InBox.sum fun i _ => hd i
  have hw := compare_norm hν hl (hv.smul (r:ℝ))
  rw [Shell.mirror_smul,abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ))] at hw
  refine hw.trans ?_
  rw [jump,divergence,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine (Displacement.sum_le hν (fun i _ => (hi i).sub ((hd i).smul _))).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, 2*cost*((r:ℝ)/s)^2 * B := by
      refine Finset.sum_le_sum fun i _ =>
        (long_stride_error hν (hU i j) hr hq hs i).trans (mul_le_mul_of_nonneg_left (hB i j) ?_)
      have := cost_pos
      positivity
    _ = _ := by simp; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
