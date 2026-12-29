module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center

/-! Summing the pointwise hit bound over the horizontal plate gives
the expected plate clock with its area-normalized scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Filter NonGaussian NonGaussian.Bridge
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Threshold (free_at_chi)
open Current.Twist.Row
open Current.Twist.Row.Aperture.Time (graph hit)
open Thermal.Length Thermal.Length.Arrival
open StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal

local notation "ν₀" => XY.freeState betaChi

private theorem hit_eq (N : ℕ) (q : ↥(box N) → ℝ) (z : Site) (t : ℕ) (a b : ↥(box N)) :
    (sample q a b (touch z t)).toReal = hit N q z t a b := by
  unfold sample Current.Twist.Row.Aperture.Time.hit visit
  congr 1
  unfold tested
  refine tsum_congr fun w => ?_
  simp only [touch,Set.mem_ofPred_eq,List.mem_toFinset,mark,cube,graph]
  by_cases hw : ∃ i ∈ w, (i : Site) - z ∈ box t
  · simp only [hw,ite_true]
  · simp only [hw,ite_false]

theorem hit_plate :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ q z, Linear.Clear (N := N) q z (L*2^(j+3)) → ∀ a b : ↥(box N),
        (↑(100*2^j:ℕ):ℝ) ≤ ‖a.val-b.val‖ →
        (sample q a b (touch z (2^j))).toReal ^ 2 * unit (2^(j+3)) ≤
          C * response (graph N) q a b *
            Chain.see (graph N) q a b (Label.clock q (plate (2^(j+3)) 0) (place N z)) := by
  obtain ⟨L,hL,C,hC,h⟩ := Point.uniform
  refine ⟨L,hL,2*C,by positivity,?_⟩
  filter_upwards [h] with j hj
  filter_upwards [hj] with N hN
  intro q z hq a b hab
  let t : ℕ := 2^(j+3)
  let A := plate t 0
  let D := hit N q z (2^j) a b ^ 2 * amplitude ν₀ t
  have ht : 1 ≤ t := one_le_pow₀ one_le_two
  have hnonneg : 0 ≤ D := mul_nonneg (sq_nonneg _) (amplitude_pos free_at_chi _).le
  have hsum := Finset.sum_le_sum (s := A)
    (fun u hu => hN q z hq a b hab u (by simpa only [sub_zero] using (mem_plate.mp hu).1))
  change (∑ _ ∈ A, D) ≤
    ∑ u ∈ A, C * response (graph N) q a b * four (graph N) a b (place N z u) (place N z u) q at hsum
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hsum
  rw [hit_eq,Label.first_moment _ _ _ _ _ _ hq.nonneg,Label.diagonal]
  change hit N q z (2^j) a b ^ 2 * unit t ≤
    2*C * response (graph N) q a b *
      ((∑ u ∈ A, four (graph N) a b (place N z u) (place N z u) q)/2)
  calc
    _ = (t:ℝ)^2 * D := by rw [unit]; unfold D; ring
    _ ≤ (A.card:ℝ) * D := mul_le_mul_of_nonneg_right (plate_size ht 0).1 hnonneg
    _ ≤ _ := hsum.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
