module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Block.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel

/-!
# Exact covariance rows of the outer white report
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

open Block (row)

variable {T : ℝ}

/-- The normalization is for the full spin dot product, so a single
real coordinate carries the factor one half. -/
theorem entry (hν : IsFreeBoundaryState betaChi ν) (i j : Index r) :
    row ν.toMeasure (signal ν T r) (signal ν T r) i j =
      if i.2 = j.2 then amplitude ν T r ^ 2 / 2 * twoPoint ν (j.1.val - i.1.val) else 0 := by
  obtain ⟨hs,hi,_⟩ := Threshold.reflected hν
  have he (σ : SpinConfiguration 2) : signal ν T r σ i * signal ν T r σ j =
      amplitude ν T r ^ 2 * ((σ i.1.val).val i.2 * (σ j.1.val).val j.2) := by
    unfold signal
    ring
  unfold Block.row
  simp_rw [he]
  rw [integral_const_mul]
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h,h]
    have hh : (∫ σ, (σ i.1.val).val j.2 * (σ j.1.val).val j.2 ∂ν.toMeasure) =
        twoPoint ν (j.1.val-i.1.val)/2 := by
      have hp := hi.coordinate_pair hs.stationary j.2 i.1.val j.1.val
      rw [show ((2:ℕ+):ℝ) = 2 by norm_num] at hp
      exact hp
    rw [hh]
    ring
  · have hh : (∫ σ, (σ i.1.val).val i.2 * (σ j.1.val).val j.2 ∂ν.toMeasure) = 0 :=
      hi.coordinate_pair_zero h _ _
    rw [ite_eq_right h,hh,mul_zero]

theorem sparse_square (c : Fin 2) (u : ℝ) (f : Site → ℝ) :
    (∑ j : Index r, (if c = j.2 then u * f j.1.val else 0)^2) =
      u^2 * ∑ x ∈ band r, (f x)^2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_bij (fun x _ => x.val) (fun _ _ => Subtype.property _)
    (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y,hy⟩,Finset.mem_univ _,rfl⟩) ?_
  intro x _
  rw [Finset.sum_eq_single c]
  · simp [mul_pow]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),zero_pow (by decide : (2:ℕ) ≠ 0)]
  · simp

theorem row_square (hν : IsFreeBoundaryState betaChi ν) (i : Index r) :
    (∑ j, row ν.toMeasure (signal ν T r) (signal ν T r) i j ^ 2) =
      (amplitude ν T r ^ 2 / 2)^2 * ∑ x ∈ band r, twoPoint ν (x-i.1.val)^2 := by
  simp only [entry hν]
  exact sparse_square i.2 _ (fun x => twoPoint ν (x-i.1.val))

theorem row_gap (hν : IsFreeBoundaryState betaChi ν) (i k : Index r) (h : i.2 = k.2) :
    (∑ j, (row ν.toMeasure (signal ν T r) (signal ν T r) i j -
      row ν.toMeasure (signal ν T r) (signal ν T r) k j)^2) =
      (amplitude ν T r ^ 2 / 2)^2 *
        ∑ x ∈ band r, (twoPoint ν (x-i.1.val)-twoPoint ν (x-k.1.val))^2 := by
  refine Eq.trans ?_ (sparse_square (r := r) i.2 (amplitude ν T r ^ 2 / 2)
    (fun x => twoPoint ν (x-i.1.val)-twoPoint ν (x-k.1.val)))
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [entry hν,h]
  split <;> ring

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
