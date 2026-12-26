module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup

/-! Two disjoint bridge words retain the full mass of the independent
second word when the first bridge changes the radii at its visited sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian NonGaussian.Bridge NonGaussian.Bridge.Chain MeasureTheory
open scoped ENNReal

/-- Integrating the holding times of a word leaves every other radius unchanged. -/
private theorem integrate_off_word {I : Type} [DecidableEq I] (u : List I)
    {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1)
    {F H : Reading I}
    (hm : ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → (∀ i ∉ u, r i = q i) → F r ≤ H r) :
    integrate u F q ≤ integrate u H q := by
  induction u generalizing q with
  | nil => exact hm q hq hQ (fun _ _ => rfl)
  | cons i u ih =>
    rw [integrate, integrate, primitive, primitive]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ih
      (record_nonneg (a := i) (h := initial q) hq ht.1.le)
      ((record_le (a := i) (h := initial q) ht.2.le).trans hQ) ?_
    intro r hr hR he
    apply hm r hr hR
    intro j hj
    rw [he j (fun h => hj (List.mem_cons_of_mem _ h)),
      Function.update_of_ne (fun h => hj (List.mem_cons.mpr (.inl h)))]

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

private theorem avoiding_le (c d : I) (u : List I) {r : I → ℝ} (hr : 0 ≤ r) (hR : r ≤ 1)
    (he : ∀ i ∉ u, r i = 1) :
    (∑' v : List I, if ∀ x ∈ u, x ∉ v then ordinary g 1 c d v else 0) ≤
      ENNReal.ofReal (response g r c d) := by
  rw [← ordinary_total g hr c d]
  refine tsum_le_tsum fun v => ?_
  split
  · rename_i hd
    exact Prediction.ordinary_mono g hr hR fun i hi => he i (fun h => hd i h hi)
  exact zero_le

theorem separate (a b c d : I) : disjointMass g a b c d ≤
    ENNReal.ofReal (∫ t, response g (t 0) c d ∂Marked.law g 1 a b) := by
  refine (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp ?_
  rw [← read_end g a b (q := 1) zero_le_one le_rfl (continuous_response g c d)
    (fun _ _ _ => response_nonneg ..)
    (A := fun r => Z g r * ENNReal.ofReal (response g r c d)) (fun _ _ _ => rfl),
    disjointMass, ← ENNReal.tsum_mul_left, act]
  refine tsum_le_tsum fun u => ?_
  let L := ∑' v : List I, if ∀ x ∈ u, x ∉ v then ordinary g 1 c d v else 0
  have hL : (∑' v : List I, if ∀ x ∈ u, x ∉ v then
      ordinary g 1 a b u * ordinary g 1 c d v else 0) = ordinary g 1 a b u * L := by
    simp only [L, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [hL, ← mul_assoc, ← bare_vacuum, mul_assoc, mul_comm _ L,
    ← integrate_smul u (measurable_Z g)]
  refine mul_le_mul_right (integrate_off_word u zero_le_one le_rfl ?_) _
  intro r hr hR he
  rw [mul_comm L]
  exact mul_le_mul_right (avoiding_le g c d u hr hR he) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
