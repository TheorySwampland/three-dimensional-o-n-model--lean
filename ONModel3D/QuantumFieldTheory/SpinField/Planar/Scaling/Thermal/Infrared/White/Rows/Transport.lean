module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport

/-! Active-state covariance rows and a common translation estimate.
The nonlocal part uses reflection and the spin displacement estimate
at the actual temperature of the current row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian MeasureTheory Filter
open Collision (State)
open Length.Return (Active)
open Stress.Fixed.Construction.Displacement.Report.White (unit floor_geometry)

open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
  (Index band signal amplitude close_square translated_square sparse_square)
open Block (row)

variable {ν : State} {r R b : ℕ} {T M : ℝ}

/-- The normalization is for the full spin dot product, so a single
real coordinate carries the factor one half. -/
theorem entry (hν : Active ν) (i j : Index r) :
    row ν.toMeasure (signal ν T r) (signal ν T r) i j =
      if i.2 = j.2 then amplitude ν T r ^ 2 / 2 * twoPoint ν (j.1.val - i.1.val) else 0 := by
  have hs := hν.regular.reflection
  have hi := hν.regular.symmetric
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

theorem row_square (hν : Active ν) (i : Index r) :
    (∑ j, row ν.toMeasure (signal ν T r) (signal ν T r) i j ^ 2) =
      (amplitude ν T r ^ 2 / 2)^2 * ∑ x ∈ band r, twoPoint ν (x-i.1.val)^2 := by
  simp only [entry hν]
  exact sparse_square i.2 _ (fun x => twoPoint ν (x-i.1.val))

theorem row_gap (hν : Active ν) (i k : Index r) (h : i.2 = k.2) :
    (∑ j, (row ν.toMeasure (signal ν T r) (signal ν T r) i j -
      row ν.toMeasure (signal ν T r) (signal ν T r) k j)^2) =
      (amplitude ν T r ^ 2 / 2)^2 *
        ∑ x ∈ band r, (twoPoint ν (x-i.1.val)-twoPoint ν (x-k.1.val))^2 := by
  refine Eq.trans ?_ (sparse_square (r := r) i.2 (amplitude ν T r ^ 2 / 2)
    (fun x => twoPoint ν (x-i.1.val)-twoPoint ν (x-k.1.val)))
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [entry hν,h]
  split <;> ring

variable {x y : Site} {S : Finset Site}

theorem far_square (hν : Active ν)
    (hx : ∀ z ∈ S, z-x ∈ box R) (hy : ∀ z ∈ S, z-y ∈ box R)
    (hm : 0 ≤ M) (h : ∀ z ∈ S, |twoPoint ν (z-x) - twoPoint ν (z-y)| ≤ M) :
    (∑ z ∈ S, (twoPoint ν (z-x)-twoPoint ν (z-y))^2) ≤ 2*M*boxSum ν R := by
  have hu (z : Site) (hz : z ∈ S) : (twoPoint ν (z-x)-twoPoint ν (z-y))^2 ≤
      M * (twoPoint ν (z-x)+twoPoint ν (z-y)) := by
    rw [← sq_abs,sq]
    refine mul_le_mul (h z hz) ?_ (abs_nonneg _) hm
    simpa only [abs_of_nonneg (hν.twoPoint_nonneg _)] using
      abs_sub (twoPoint ν (z-x)) (twoPoint ν (z-y))
  have hh (a : Site) (ha : ∀ z ∈ S, z-a ∈ box R) :
      (∑ z ∈ S, twoPoint ν (z-a)) ≤ boxSum ν R :=
    sum_spinTwoPoint_le (hν.twoPoint_nonneg) ha
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hh _ hx) (hh _ hy)) hm).trans_eq (by ring)

theorem point_gap (hν : Active ν) {z : Site}
    (hxy : x-y ∈ box b) (hz : z-x ∉ box (14*b)) (hm : 0 ≤ M)
    (hM : ∀ w : Site, (b:ℝ) ≤ dist w 0 → twoPoint ν w ≤ M) :
    |twoPoint ν (z-x) - twoPoint ν (z-y)| ≤
      5 * dist (x-y) 0 * (M / ((b:ℝ)+1)) := by
  have hh := hν.regular.reflection
  have hs := hν.regular.symmetric
  have he : 4 * (b:ℝ) + 10 * dist (x-y) 0 ≤ dist (z-x) 0 := by
    have hn : ((14*b:ℕ):ℝ) < ‖z-x‖ := lt_of_not_ge (fun h => hz (mem_box_norm.mpr h))
    rw [dist_zero_right,dist_zero_right]
    push_cast at hn
    linarith only [hn,mem_box_norm.mp hxy]
  have h := spinTwoPoint_displacement hh hs (hν.twoPoint_nonneg) hm hM he
  rw [show z-x+(x-y) = z-y by abel, abs_sub_comm] at h
  exact h

theorem split_row (hν : Active ν)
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


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
