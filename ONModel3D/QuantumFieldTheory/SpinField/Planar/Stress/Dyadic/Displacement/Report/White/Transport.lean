module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SpinPath
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-!
# Near and far estimates for translated covariance rows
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

open Threshold (boxSum_pos boxSum_mono twoPoint_nonneg)

variable {x y : Site} {R b : ℕ} {S : Finset Site} {M : ℝ}

theorem translated_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hs : ∀ z ∈ S, z-x ∈ box R) :
    (∑ z ∈ S, twoPoint ν (z-x)^2) ≤ ∑ z ∈ box R, twoPoint ν z ^ 2 := by
  have hi : Set.InjOn (fun z => z-x) (S : Set Site) :=
    fun _ _ _ _ he => sub_left_injective he
  rw [← Finset.sum_image (f := fun z => twoPoint ν z ^ 2) hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact hs z hz

theorem close_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hx : ∀ z ∈ S, z-x ∈ box R) (hy : ∀ z ∈ S, z-y ∈ box R) :
    (∑ z ∈ S, (twoPoint ν (z-x)-twoPoint ν (z-y))^2) ≤
      4 * ∑ z ∈ box R, twoPoint ν z ^ 2 := by
  refine (Finset.sum_le_sum (s := S) (g := fun z => 2 *
    (twoPoint ν (z-x)^2 + twoPoint ν (z-y)^2)) (fun z _ => ?_)).trans ?_
  · nlinarith only [sq_nonneg (twoPoint ν (z-x)+twoPoint ν (z-y))]
  · rw [← Finset.mul_sum,Finset.sum_add_distrib]
    linarith only [translated_square ν hx,translated_square ν hy]

theorem far_square (hν : IsFreeBoundaryState betaChi ν)
    (hx : ∀ z ∈ S, z-x ∈ box R) (hy : ∀ z ∈ S, z-y ∈ box R)
    (hm : 0 ≤ M) (h : ∀ z ∈ S, |twoPoint ν (z-x) - twoPoint ν (z-y)| ≤ M) :
    (∑ z ∈ S, (twoPoint ν (z-x)-twoPoint ν (z-y))^2) ≤ 2*M*boxSum ν R := by
  have hu (z : Site) (hz : z ∈ S) : (twoPoint ν (z-x)-twoPoint ν (z-y))^2 ≤
      M * (twoPoint ν (z-x)+twoPoint ν (z-y)) := by
    rw [← sq_abs,sq]
    refine mul_le_mul (h z hz) ?_ (abs_nonneg _) hm
    simpa only [abs_of_nonneg (twoPoint_nonneg hν _)] using
      abs_sub (twoPoint ν (z-x)) (twoPoint ν (z-y))
  have hh (a : Site) (ha : ∀ z ∈ S, z-a ∈ box R) :
      (∑ z ∈ S, twoPoint ν (z-a)) ≤ boxSum ν R :=
    sum_spinTwoPoint_le (twoPoint_nonneg hν) ha
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hh _ hx) (hh _ hy)) hm).trans_eq (by ring)

theorem point_gap (hν : IsFreeBoundaryState betaChi ν) {z : Site}
    (hxy : x-y ∈ box b) (hz : z-x ∉ box (14*b)) (hm : 0 ≤ M)
    (hM : ∀ w : Site, (b:ℝ) ≤ dist w 0 → twoPoint ν w ≤ M) :
    |twoPoint ν (z-x) - twoPoint ν (z-y)| ≤
      5 * dist (x-y) 0 * (M / ((b:ℝ)+1)) := by
  obtain ⟨hh,hs,_⟩ := Threshold.reflected hν
  have he : 4 * (b:ℝ) + 10 * dist (x-y) 0 ≤ dist (z-x) 0 := by
    have hn : ((14*b:ℕ):ℝ) < ‖z-x‖ := lt_of_not_ge (fun h => hz (mem_box_norm.mpr h))
    rw [dist_zero_right,dist_zero_right]
    push_cast at hn
    linarith only [hn,mem_box_norm.mp hxy]
  have h := spinTwoPoint_displacement hh hs (twoPoint_nonneg hν) hm hM he
  rw [show z-x+(x-y) = z-y by abel, abs_sub_comm] at h
  exact h

theorem split_row (hν : IsFreeBoundaryState betaChi ν)
    (hx : ∀ z ∈ S, z-x ∈ box R) (hy : ∀ z ∈ S, z-y ∈ box R)
    (hxy : x-y ∈ box b) (hm : 0 ≤ M)
    (hM : ∀ w : Site, (b:ℝ) ≤ dist w 0 → twoPoint ν w ≤ M) :
    (∑ z ∈ S, (twoPoint ν (z-x) - twoPoint ν (z-y))^2) ≤
      4 * (∑ z ∈ box (15*b), twoPoint ν z ^ 2) +
        2 * (5 * dist (x-y) 0 * (M / ((b:ℝ)+1))) * boxSum ν R := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => z-x ∈ box (14*b))]
  apply add_le_add
  · apply close_square
    · exact fun z hz => Cut.box_subset (by omega : 14*b ≤ 15*b) (Finset.mem_filter.mp hz).2
    · intro z hz
      rw [show z-y = z-x+(x-y) by abel, mem_box_norm]
      have hn := mem_box_norm.mp (Finset.mem_filter.mp hz).2
      push_cast at hn ⊢
      exact (norm_add_le _ _).trans (by linarith only [hn,mem_box_norm.mp hxy])
  · exact far_square hν (fun _ hz => hx _ (Finset.mem_filter.mp hz).1)
      (fun _ hz => hy _ (Finset.mem_filter.mp hz).1) (by positivity)
      (fun _ hz => point_gap hν hxy (Finset.mem_filter.mp hz).2 hm hM)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
