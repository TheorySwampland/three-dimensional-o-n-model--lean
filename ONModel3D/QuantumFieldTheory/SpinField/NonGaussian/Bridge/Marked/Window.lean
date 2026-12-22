module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Count

/-! Package a finite terminal set and the complete spatial word in
a single countable space. The larger target row after the switch
uses the very same space, with a different endpoint indicator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory Height Trial
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (q : I → ℝ) (a : I) (T : Finset I)

def words (f : (I → ℝ) → ℝ≥0∞) (z : I × List I) :=
  if z.1 ∈ T then read g q a z.1 f z.2 else 0

theorem sum_words (f : (I → ℝ) → ℝ≥0∞) :
    (∑' z, words g q a T f z) = ∑ b ∈ T, total g q a b f := by
  rw [tsum_prod',tsum_fintype,← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun b hb => tsum_congr fun w => ite_eq_left hb
  · exact fun b _ hb => tsum_eq_zero_iff.mpr fun w => ite_eq_right hb

theorem ordinary_sum (hq : 0 ≤ q) :
    (∑' z, words g q a T 1 z) = ENNReal.ofReal (∑ b ∈ T, response g q a b) := by
  rw [sum_words,ENNReal.ofReal_sum_of_nonneg (fun b _ => response_nonneg g q a b)]
  exact Finset.sum_congr rfl fun b _ => total_one g hq _ _

theorem row_one (hq : 0 ≤ q) :
    row g q a T 1 = ENNReal.ofReal (∑ b ∈ T, response g q a b) := by
  simp only [row,tested,Pi.one_apply,one_mul,ordinary_total g hq,
    ENNReal.ofReal_sum_of_nonneg (fun b _ => response_nonneg g q a b)]

theorem weighted_words (V : I × List I → ℝ≥0∞) :
    weighted V (words g q a T 1) = row g q a T (fun b w => V (b,w)) := by
  rw [weighted,tsum_prod',tsum_fintype,← Finset.sum_subset (Finset.subset_univ T)]
  · refine Finset.sum_congr rfl fun b hb => tsum_congr fun w => ?_
    simp only [words,ite_eq_left hb,read_one]
  · intro b _ hb
    simp [words,hb]

theorem child_words {D : Type*} [DecidableEq D] (index : I → D) (d : D)
    (f : (I → ℝ) → ℝ≥0∞) :
    child (fun z => index z.1) d (words g q a T f) =
      words g q a (T.filter fun b => index b = d) f := by
  funext z
  by_cases h : index z.1 = d <;> simp [child,words,h]

theorem passed_words {Ω : Type*} (A : List I → Set Ω) (u : Ω) (hit good : I → Prop)
    (h : ∀ w, u ∈ A w ↔ First hit good w) (f : (I → ℝ) → ℝ≥0∞) :
    passed (fun z : I × List I => A z.2) (words g q a T f) u =
      screened g q a T f hit good := by
  rw [passed,tsum_prod',tsum_fintype,← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun b hb => tsum_congr fun w => by
      simp only [words,ite_eq_left hb,Set.indicator,h w]
  · intro b _ hb
    simp [words,hb]

theorem word_square {Z : (I → ℝ) → ℝ} (hz : Measurable Z)
    {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (w : I × List I) :
    SquareBound c C (words g q a T 1 w)
      (words g q a T (fun r => ENNReal.ofReal (Z r)) w)
      (words g q a T (fun r => ENNReal.ofReal (Z r^2)) w) := by
  by_cases h : w.1 ∈ T
  · simp only [words,ite_eq_left h,read_one]
    exact square g q a _ hz hc hC _
  · simp [words,h,SquareBound]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
