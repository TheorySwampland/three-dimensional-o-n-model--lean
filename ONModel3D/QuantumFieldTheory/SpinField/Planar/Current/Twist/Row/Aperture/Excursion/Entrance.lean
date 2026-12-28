module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marked

/-! Only actual jumps contribute to the first entrance, even when
the remaining table is tested by an arbitrary nonnegative reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

theorem enter_le (hq : 0 ≤ q) (ha : ¬ D a) {F H : I → Reading I}
    (h : ∀ j r, Entered G q D j r → F j r ≤ H j r) :
    enter G q a D F ≤ enter G q a D H := by
  refine tsum_le_tsum fun p => ?_
  by_cases hj : ∃ i, ¬ D i ∧ G.jump i p.val.2 ≠ 0
  · exact arrival_mono G hq fun t ht ht' he =>
      h _ _ ⟨p.property.1,hj,ht,ht',fun i hi => he i fun hm => p.property.2.1 i hm hi⟩
  rcases p with ⟨⟨u,j⟩,hd,hu,_⟩
  simp only at hj
  change arrival G q a j u _ ≤ arrival G q a j u _
  cases u with
  | nil =>
    have hn : j ≠ a := fun he => ha (he ▸ hd)
    simp [arrival,hn]
  | cons i w =>
    by_cases hi : i = a
    · subst i
      have hz : G.jump (finish a w) j = 0 :=
        Classical.byContradiction fun hn => hj ⟨_,hu _ (finish_mem a w),hn⟩
      have hzero (f : History I → ℝ≥0∞) : run G (finish a w) [j] f = fun _ => 0 := by
        funext r
        rw [run_cons,hz,ENNReal.ofReal_zero,zero_mul]
      simp only [arrival,List.cons_append,List.tail_cons,run_append,hzero,run_zero,le_refl]
    simp [arrival,hi]

theorem terminal_le (hq : 0 ≤ q) (a b : I) {F : Reading I} {C : ℝ≥0∞}
    (hF : ∀ r, 0 ≤ r → r ≤ q → F r ≤ C) (w : List I) :
    Marked.read G q a b F w ≤ C * ordinary G q a b w := by
  rw [← read_const]
  cases w with
  | nil => rfl
  | cons i w =>
    rw [Marked.read,Marked.read]
    split
    · refine ENNReal.div_le_div_right (run_mono G _ _ (show 0 ≤ (initial q) 0 from hq) ?_) _
      intro t ht ht' _ _
      refine hold_mono _ _ fun s hs => ?_
      exact mul_le_mul_right (hF _ (record_nonneg ht hs.1.le) ((record_le hs.2.le).trans ht')) _
    exact le_rfl

theorem read_le (hq : 0 ≤ q) (a b : I) (A : I → Prop) {F : Reading I} {C : ℝ≥0∞}
    (hF : ∀ r, 0 ≤ r → r ≤ q → F r ≤ C) :
    read G q a b A F ≤ C * visit G q a b A := by
  rw [visit,tested,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun w =>
    (mul_le_mul_right (terminal_le G hq a b hF w) _).trans_eq (mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
