module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Continuity

/-!
# Compression from the relative susceptibility power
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

variable {η L : ℝ}

theorem normalize (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (T D : ℝ) :
    (amplitude ν T r ^ 2 / 2)^2 * (D * unit ν (2*(3*r))) =
      T^4 / 864 * D / (r:ℝ)^3 := by
  have hx := Threshold.boxSum_pos hν (2*(3*r))
  rw [amplitude,div_pow,div_pow,Real.sq_sqrt hx.le]
  unfold unit
  push_cast
  field_simp
  ring

theorem rows_of_regular (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) :
    Rows ν := by
  intro T hT
  obtain ⟨D,hD,h⟩ := bubble_le hν hη hL hg
  let C := T^4 / 864
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C*D,by positivity,fun d hd => ?_⟩
  obtain ⟨n,hn,hn'⟩ := difference_small hν hη hL hg (show 0 < d/C by positivity)
  refine ⟨n,hn,?_⟩
  filter_upwards [hn',eventually_gt_atTop 0] with r hr hr'
  constructor
  · intro i
    have hx (z : Site) (hz : z ∈ band r) : z-i.1.val ∈ box (2*(3*r)) :=
      sub_mem_double_box (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp i.1.property).1
    have hb := (translated_square ν hx).trans (h _ (by omega))
    rw [row_square hν]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (normalize hν hr' T D)
  · intro i k hik hdiff
    have hb := hr _ i.1.property _ k.1.property hdiff
    rw [row_gap hν i k hik]
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
    rw [normalize hν hr' T (d/C)]
    exact congrArg (· / (r:ℝ)^3) (mul_div_cancel₀ d hC.ne')

theorem compress (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) :
    Compress ν :=
  (rows_of_regular hν hη hL hg).compress hν

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
