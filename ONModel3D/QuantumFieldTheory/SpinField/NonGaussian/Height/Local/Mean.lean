module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison

/-! Compare the actual incoming response at each point of the enclosure with its sum over that enclosure. The comparison constant is common to all five-sixths records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Critical (slidingConstant slidingConstant_pos)
open Relative.Probe (frame_span)
variable {d : ℝ}

def outerRecord (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :=
  IsRecord (dyadicLog (boxSum ν)) (5/6) i

def LowerRow (d : ℝ) (q : ↥Λ → ℝ) (i : ℕ) (x : Site) : Prop :=
  ∀ a z : ↥Λ, z.val ∈ frame x i →
    d * (∑ y ∈ observedSites Λ (frame x i), response G q a y) ≤
      (↑(2^i:ℕ):ℝ)^3 * response G q a z

theorem mean (hν : IsFreeBoundaryState betaChi ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i : ℕ in atTop, outerRecord ν i →
    ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {x}, q ≤ 1 →
      Relative.Pristine ν q (observedSites Λ (frame x i)) → LowerRow d q i x := by
  obtain ⟨c,hc,he⟩ := axial_lower_record hν (3*32)
  have hs := slidingConstant_pos
  refine ⟨(c/2)/(4 * slidingConstant * (↑(32:ℕ):ℝ)^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with v hv
  intro hr V p u hp hd j z hz
  have hm := (mem_observedSites V _ _).mpr hz
  have ht (w : ↥V) (hw : w ∈ observedSites V (frame u v)) : w.val ∈ frame u v :=
    (mem_observedSites _ _ _).mp hw
  refine Marked.free_mean hν hp hd.clean (hd.clean z hm) (by decide) (by positivity)
    (half_pos hc) ?_ (fun _ hi _ hj => frame_span (ht _ hi) (ht _ hj)) j
  intro w hw
  have hl := he v hv hr
  rw [← boxDensity_dyadic,Nat.mul_assoc 3] at hl
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (hl.trans (Charge.twoPoint_axis_le hν
    (Charge.Cube.l1_le (frame_span (ht w hw) hz)))) zero_le_two).trans (hd.lower z hm w hw)

theorem frame_subset (h : points T ⊆ frame x i) : T ⊆ observedSites Λ (frame x i) :=
  fun _ ht => (mem_observedSites _ _ _).mpr (h ((points_in T).mpr ht))

theorem LowerRow.small (h : LowerRow d q i x) (hd : 0 < d)
    (ht : points T ⊆ frame x i) (a z : ↥Λ) (hz : z.val ∈ frame x i) :
    d * (∑ y ∈ T, response G q a y) ≤ (↑(2^i:ℕ):ℝ)^3 * response G q a z := by
  refine le_trans ?_ (h a z hz)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (frame_subset ht) (fun _ _ _ => response_nonneg ..)) hd.le

theorem LowerRow.total (h : LowerRow d q i x) (hd : 0 < d)
    (ht : points T ⊆ frame x i) (hc : T.card = (2^i)^3) (a : ↥Λ) :
    (∑ y ∈ observedSites Λ (frame x i), response G q a y) ≤
      (1/d) * ∑ y ∈ T, response G q a y :=
  Marked.enlarged_row T _ a (by positivity : 0 < (↑(2^i:ℕ):ℝ)^3) hd
    (by exact_mod_cast hc.ge) (fun z hz => h a z (ht ((points_in T).mpr hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local
end
