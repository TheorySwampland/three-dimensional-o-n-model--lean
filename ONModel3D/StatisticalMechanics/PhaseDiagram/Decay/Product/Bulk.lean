module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Chain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Result

/-! Sums of the two-point function over boxes. At a radius where the sum grows
by a factor three, the axial value is comparable with the mean over the box and
the kernel is comparable with it in a small cube around the axis point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.Critical (susceptibility slidingConstant)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The sum of the first charge over a box. -/
def bulk (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  ∑ x ∈ box R, charge i j 1 ν x

theorem bulk_eq (h : BoundaryState β ν) (i j : Fin N) (R : ℕ) :
    bulk i j ν R = 2 / N * susceptibility ν R := by
  simp only [bulk, Axis.charge_one_eq h, susceptibility, Finset.mul_sum]

theorem mem_box {x : Site} {R : ℕ} : x ∈ box R ↔ radius x ≤ R := by
  rw [Growth.radius_le_iff, box, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc]
  omega

theorem card_box (R : ℕ) : (box R).card = (2 * R + 1) ^ 3 := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

theorem box_mono {R S : ℕ} (h : R ≤ S) : box R ⊆ box S := fun _ hx =>
  mem_box.mpr ((mem_box.mp hx).trans h)

theorem bulk_mono (h : BoundaryState β ν) (i j : Fin N) : Monotone (bulk i j ν) := fun _ _ hr =>
  Finset.sum_le_sum_of_subset_of_nonneg (box_mono hr) fun _ _ _ => charge_nonneg h _

/-- The sum over the differences with a finite set is bounded by a box sum. -/
theorem sum_diff_le (h : BoundaryState β ν) (i j : Fin N) {A : Finset Site} {w : Site} {m : ℕ}
    (hA : ∀ a ∈ A, radius (w - a) ≤ m) :
    ∑ a ∈ A, charge i j 1 ν (w - a) ≤ bulk i j ν m := by
  classical
  rw [← Finset.sum_image (f := charge i j 1 ν) (g := fun a => w - a)
    fun a _ b _ hab => sub_right_injective hab]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => charge_nonneg h _
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact mem_box.mpr (hA a ha)

/-- Fixed multiples of a radius, from the sliding scale bound. -/
theorem bulk_scale (h : BoundaryState β ν) (i j : Fin N) {R S : ℕ} (hR : 1 ≤ R) (hS : R ≤ S) :
    bulk i j ν S / (S : ℝ) ^ 2 ≤ slidingConstant * (bulk i j ν R / (R : ℝ) ^ 2) := by
  have hs := mul_le_mul_of_nonneg_left (h.scale R S hR hS) (show (0 : ℝ) ≤ 2 / N by positivity)
  rw [bulk_eq h, bulk_eq h]
  calc _ = 2 / (N : ℝ) * (susceptibility ν S / (S : ℝ) ^ 2) := by ring
    _ ≤ _ := hs
    _ = _ := by ring

theorem cube_le_sum (R : ℕ) :
    (R : ℝ) ^ 3 ≤ 3 * ∑ u ∈ Finset.range (R + 1), (1 + (u : ℝ)) ^ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith only [ih, (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

section
variable (hij : i ≠ j) (h : BoundaryState β ν)
include hij h

theorem bulk_pos (R : ℕ) : 0 < bulk i j ν R := by
  refine Finset.sum_pos' (fun _ _ => charge_nonneg h _) ⟨0, mem_box.mpr ?_, ?_⟩
  · rw [Growth.radius_eq_zero.mpr rfl]
    exact Nat.zero_le R
  · have := Axis.axis_pos h hij (.inl rfl) 0
    simpa [axis] using this

/-- The axial value is at most a multiple of the mean over the box. -/
theorem axial_le_bulk : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, (R : ℝ) ^ 3 * axial i j ν R ≤ C * bulk i j ν R := by
  obtain ⟨C, hC, hs⟩ := Axis.axis_sum
  refine ⟨3 * C, by positivity, fun R => ?_⟩
  have h1 := (hs h hij (.inl rfl) R).1
  have h2 : (∑ u ∈ Finset.range (R + 1), (1 + (u : ℝ)) ^ 2) * axial i j ν R ≤
      ∑ u ∈ Finset.range (R + 1), (1 + (u : ℝ)) ^ 2 * charge i j 1 ν (axis u) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact axial_anti (i := i) (j := j) h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
  have h3 := mul_le_mul_of_nonneg_right (cube_le_sum R) (axial_nonneg (i := i) (j := j) h R)
  unfold bulk
  linarith only [h1, h2, h3]

omit hij in
/-- Growth by a factor three gives the opposite comparison. -/
theorem bulk_le_axial {S : ℕ} (hS : 1 ≤ S) (hf : 3 * bulk i j ν S ≤ bulk i j ν (2 * S)) :
    bulk i j ν S ≤ 63 * ((S : ℝ) ^ 3 * axial i j ν S) := by
  classical
  have hd := Finset.sum_sdiff (f := charge i j 1 ν) (box_mono (show S ≤ 2 * S by omega))
  have hb : ∑ x ∈ box (2 * S) \ box S, charge i j 1 ν x ≤
      ((box (2 * S)).card : ℝ) * axial i j ν S := by
    have h1 := Finset.sum_le_card_nsmul (box (2 * S) \ box S) (charge i j 1 ν) (axial i j ν S)
      fun x hx => by
        have hx' : S ≤ radius x := by
          have := (Finset.mem_sdiff.mp hx).2
          rw [mem_box] at this
          omega
        exact (Axis.reading_one h i j).le_axis (by rw [← Growth.radius_cast]; exact_mod_cast hx')
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (axial_nonneg h _))
  have hc : ((box (2 * S)).card : ℝ) ≤ 125 * (S : ℝ) ^ 3 := by
    rw [card_box]
    push_cast
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    calc (2 * (2 * (S : ℝ)) + 1) ^ 3 ≤ (5 * (S : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right hc (axial_nonneg (i := i) (j := j) h S)
  change _ + bulk i j ν S = bulk i j ν (2 * S) at hd
  have h0 : 0 ≤ (S : ℝ) ^ 3 * axial i j ν S := mul_nonneg (by positivity) (axial_nonneg h _)
  linarith only [hd, hb, hm, hf, h0]

/-- At a radius of growth the ordinary axial value is regular on both sides. -/
theorem axial_doubling : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    3 * bulk i j ν (8 * n) ≤ bulk i j ν (2 * (8 * n)) →
      axial i j ν n ≤ K * axial i j ν (8 * n) := by
  obtain ⟨C, hC, hb⟩ := axial_le_bulk hij h
  refine ⟨max 1 (C * 63 * 512), le_max_left _ _, fun n hn hf => ?_⟩
  have h1 := hb n
  have h2 := bulk_mono h i j (show n ≤ 8 * n by omega)
  have h3 := bulk_le_axial (i := i) (j := j) h (by omega) hf
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have h0 := axial_nonneg (i := i) (j := j) h (8 * n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  refine le_of_mul_le_mul_left ?_ hn3
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hC.le
  push_cast at h4
  linarith only [h1, h4]

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
