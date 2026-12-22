module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Level

/-! Take levels spaced by the upper bound for one height increment.
The half-open output bands are disjoint, so a stopped bridge is
charged at most once and there are at least r/U levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open Bridge
open scoped ENNReal

variable {I : Type} {U r β : ℝ}

theorem bands_disjoint (f : I → ℝ) (T : Finset I) (hU : 0 < U) {i j : ℕ} (hij : i < j) :
    Disjoint (band f (i*U) U T) (band f (j*U) U T) := by
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : ((i+1:ℕ):ℝ) ≤ j) hU.le
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
  exact (Finset.mem_filter.mp hi).2.2.not_ge (he.trans (Finset.mem_filter.mp hj).2.1)

theorem sum_bands [DecidableEq I] (f : I → ℝ) (T : Finset I) (hU : 0 < U)
    (m : ℕ) (P : I → ℝ≥0∞) :
    (∑ i ∈ Finset.range m, ∑ z ∈ band f (i*U) U T, P z) ≤ ∑ z ∈ T, P z := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le)
    intro z hz
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp h).1
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact bands_disjoint f T hU h
    · exact (bands_disjoint f T hU h).symm

variable {Λ : Finset Site} {hβ : 0 ≤ β} {a b : ↥Λ}
    {H : ℝ≥0∞} {F : ↥Λ → ℝ} {E : Finset ↥Λ} {B : List ↥Λ → ℝ≥0∞}

local notation "g" => freeGraph hβ Λ

theorem count (W : ↥Λ → List ↥Λ → ℝ≥0∞)
    (hB : ∀ w, B w ≤ ordinary g 1 a b w) (ha : F a < 0) (hb : r ≤ F b)
    (hU : 0 < U) (hstep : ∀ i j, (g).jump i j ≠ 0 → F j ≤ F i + U)
    (hwin : ∀ w, B w ≠ 0 → ∀ j ∈ w, 0 ≤ F j → ∀ i, F i < r → (g).jump i j ≠ 0 → j ∈ E)
    (hH : ∀ j ∈ E, ENNReal.ofReal (response g 1 j b) ≤ H)
    (hw : ∀ j ∈ E, ∀ w, Peak F j w → 1 ≤ W j w) :
    ENNReal.ofReal (r/U) * (ENNReal.ofReal (Real.exp (-(6*β))) * (∑' w, B w)) ≤
      H * ∑ j ∈ E, ∑' w, W j w * ordinary g 1 a j w := by
  let m := ⌈r/U⌉₊
  have hn : ENNReal.ofReal (r/U) ≤ m := by
    simpa using ENNReal.ofReal_le_ofReal (Nat.le_ceil (r/U))
  refine (mul_le_mul_left hn _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_range m,← Finset.sum_const]
  refine le_trans ?_ (mul_le_mul_right (sum_bands F E hU m (fun j =>
    ∑' w, W j w * ordinary g 1 a j w)) H)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht : (i:ℝ)*U < r := (lt_div_iff₀ hU).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hi))
  have ho : 0 ≤ (i:ℝ)*U := by positivity
  exact level W hB (ha.trans_le ho) (ht.le.trans hb) hstep
    (fun w h j hj hj' l hl => hwin w h j hj (ho.trans hj') l (hl.trans ht)) hH hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
