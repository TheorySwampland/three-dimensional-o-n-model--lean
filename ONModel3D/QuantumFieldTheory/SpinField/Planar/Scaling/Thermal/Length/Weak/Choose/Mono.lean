module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Price

/-! Only reachable prefixes matter. On a strict approach before
the field vertex, that vertex and every target site are intact.
The last jump into the target is a genuine physical edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Choose

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {B : I → Prop}

theorem no_jump (q : I → ℝ) {a j : I} (ha : a ≠ j) {w : List I}
    (hw : ∀ i ∈ w, G.jump i j = 0) (F : History I → ℝ≥0∞) :
    arrival G q a j w F = 0 := by
  rcases List.eq_nil_or_concat w with rfl|⟨u,i,rfl⟩
  · simp [arrival,Ne.symm ha]
  have hi := hw i (by simp)
  have hz (H : History I → ℝ≥0∞) : run G i [j] H = fun _ => 0 := by
    funext h
    rw [run_cons,hi,ENNReal.ofReal_zero,zero_mul]
  rw [List.concat_eq_append]
  cases u with
  | nil =>
    by_cases h : i = a
    · subst a
      simp [arrival,hz]
    · simp [arrival,h]
  | cons k u =>
    by_cases h : k = a
    · subst k
      have he : finish a (u ++ [i]) = i := by rw [finish_append]; rfl
      rw [arrival]
      simp only [List.cons_append,List.head?_cons,List.tail_cons,ite_true,
        run_append G a (u ++ [i]) [j],he,hz,run_zero,ENNReal.zero_div]
    · simp [arrival,h]

structure At (q : I → ℝ) (b : I) (B : I → Prop) (j : I) (r : I → ℝ) : Prop where
  entered : Entered G q B j r
  clean : r b = q b
  step : ∃ i, i ≠ b ∧ ¬ B i ∧ G.jump i j ≠ 0

variable {Z : Finset α} {f : α → ℝ} {A : α → I → Prop} {Q : ℝ} {z : α}

theorem bill_mono (hq : 0 ≤ q) (ha : ¬ A z a)
    {F H : I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ j r, At G q b (A z) j r → F j r ≤ H j r) :
    bill Z f A Q G q a b z F ≤ bill Z f A Q G q a b z H := by
  refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
  by_cases h' : ∃ i ∈ p.val.1, G.jump i p.val.2 ≠ 0
  · obtain ⟨i,hi,he⟩ := h'
    have hn := p.property.2.1 i hi
    have hb := p.property.2.2 i hi
    refine arrival_mono G hq fun t ht hu hv => h _ _
      ⟨⟨p.property.1,⟨i,hn,he⟩,ht,hu,fun k hk => hv k ?_⟩,hv b ?_,⟨i,hb,hn,he⟩⟩
    · exact fun hm => p.property.2.1 k hm hk
    · exact fun hm => p.property.2.2 b hm rfl
  · push Not at h'
    rw [no_jump G q (show a ≠ p.val.2 from fun he => ha (he.symm ▸ p.property.1)) h']
    exact zero_le

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
