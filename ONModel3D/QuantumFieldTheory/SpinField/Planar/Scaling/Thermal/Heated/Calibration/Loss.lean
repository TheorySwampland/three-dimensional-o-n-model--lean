module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Whole
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! A small variance loss in one box yields a displacement outside
a prescribed central box at which the heated pair is almost as large
as its critical counterpart. The test is made on the full state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (boxSum_pos)
open Dose (window window_eq)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r : ℕ} {β ε : ℝ}

theorem overlap (F : Site → ℝ) (hF : ∀ d, 0 ≤ F d) (R : ℕ) :
    (R : ℝ)^3 * ∑ d ∈ box R, F d ≤ ∑ x ∈ box R, ∑ y ∈ box R, F (y-x) := by
  have he (d : Site) : ((overlapping (box R) d).card : ℝ) * F d =
      ∑ x ∈ box R, if d+x ∈ box R then F d else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,overlapping]
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum
    (g := fun d => ((overlapping (box R) d).card : ℝ) * F d)
    (fun d hd => mul_le_mul_of_nonneg_right ?_ (hF d))) ?_
  · exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ R) 3).trans (Mesh.centered_overlap_lower hd)
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  let A := (box R).filter fun d => d+x ∈ box R
  have hsub : A.image (fun d => d+x) ⊆ box R := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hd).2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hF (y-x))
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h),← Finset.sum_filter]
  simp only [add_sub_cancel_right,A]
  exact le_rfl

theorem loss (hν : IsFreeBoundaryState betaChi ν) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hR : 0 < R) (h : |(∫ σ, window ν R σ ∂(XY.freeState β).toMeasure) -
      (∫ σ, window ν R σ ∂ν.toMeasure)| ≤ ε) :
    ∑ d ∈ box R, (twoPoint ν d - twoPoint (XY.freeState β) d) ≤ ε * boxSum ν R := by
  have hn (d : Site) : twoPoint (XY.freeState β) d ≤ twoPoint ν d := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact PhaseDiagram.Threshold.free_twoPoint_mono hβ.1.le hβ.2 d
  have hp : 0 < (R:ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hR) _
  apply le_of_mul_le_mul_left _ hp
  refine (overlap _ (fun d => sub_nonneg.mpr (hn d)) R).trans ?_
  rw [window_eq ν (free_regular hβ).reflection.stationary,
    window_eq ν (Mesh.input_of_free hν).reflected.stationary,abs_sub_comm,← sub_div] at h
  have hh := (div_le_iff₀ (mul_pos hp (boxSum_pos hν R))).mp (abs_le.mp h).2
  rw [mul_left_comm]
  simpa only [Finset.sum_sub_distrib] using! hh

theorem good (hν : IsFreeBoundaryState betaChi ν) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hR : 0 < R) (hr : r ≤ R) (hε : 0 < ε) (hs : boxSum ν r ≤ 1/2 * boxSum ν R)
    (h : |(∫ σ, window ν R σ ∂(XY.freeState β).toMeasure) -
      (∫ σ, window ν R σ ∂ν.toMeasure)| ≤ ε/4) :
    ∃ d ∈ box R, d ∉ box r ∧ (1-ε) * twoPoint ν d < twoPoint (XY.freeState β) d := by
  by_contra! hn
  have ht : ε * (boxSum ν R - boxSum ν r) ≤
      ∑ d ∈ box R, (twoPoint ν d - twoPoint (XY.freeState β) d) := by
    rw [boxSum,boxSum,← Finset.sum_sdiff_eq_sub (Cut.box_subset hr),Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum
      (g := fun d => twoPoint ν d - twoPoint (XY.freeState β) d) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_)
    · intro d hd
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hd
      linarith only [hn d h₁ h₂]
    intro d _ _
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact sub_nonneg.mpr (PhaseDiagram.Threshold.free_twoPoint_mono hβ.1.le hβ.2 d)
  have h₁ := ht.trans (loss hν hβ hR h)
  linarith only [h₁,mul_le_mul_of_nonneg_left hs hε.le,mul_pos hε (boxSum_pos hν R)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
