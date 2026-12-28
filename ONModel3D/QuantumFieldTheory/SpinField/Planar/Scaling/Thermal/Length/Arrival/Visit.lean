module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Total

/-! Split a visit to a small target at the first entrance to any
larger target. The comparison on a remaining graph only needs to
hold at a genuine entrance site and with the whole target intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
  {q : I → ℝ} {a b : I} {A B : I → Prop}

def mark (B : I → Prop) (w : List I) : ℝ≥0∞ :=
  if ∃ x ∈ w, B x then 1 else 0

def visit (q : I → ℝ) (a b : I) (B : I → Prop) : ℝ≥0∞ :=
  tested G q a b (mark B)

theorem visit_measurable (a b : I) (B : I → Prop) : Measurable fun q => visit G q a b B :=
  measurable_tested G _ _ _

theorem visit_le (hq : 0 ≤ q) : visit G q a b B ≤ ENNReal.ofReal (response G q a b) := by
  rw [← ordinary_total G hq]
  refine tsum_le_tsum fun w => ?_
  dsimp only [mark]
  split <;> simp

theorem visit_finite (hq : 0 ≤ q) : visit G q a b B ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (visit_le G hq)

theorem visit_mono (h : ∀ i, B i → A i) : visit G q a b B ≤ visit G q a b A := by
  refine tsum_le_tsum fun w => mul_le_mul_left ?_ _
  unfold mark
  split
  · next he =>
    obtain ⟨i,hi,hi'⟩ := he
    rw [ite_eq_left (show ∃ x ∈ w, A x from ⟨i,hi,h _ hi'⟩)]
  · exact zero_le

private theorem first (w : List I) (h : mark B w * ordinary G q a b w ≠ 0)
    (hs : ∀ i, B i → A i) : Height.First A (fun _ => True) w := by
  have he : ∃ x ∈ w, B x := by
    by_contra hn
    exact h (by simp [mark,hn])
  obtain ⟨x,hx,hb⟩ := he
  exact Height.first_of_forall hx (hs _ hb) (by simp)

omit [Fintype I] [DecidableEq I] in
private theorem mark_suffix (h : ∀ i, B i → A i) (p : Entry A) (v : List I) :
    mark B (p.word v) = mark B (p.val.2 :: v) := by
  unfold mark
  have he : (∃ x ∈ p.word v, B x) ↔ ∃ x ∈ p.val.2 :: v, B x := by
    constructor
    · rintro ⟨x,hx,hb⟩
      rcases List.mem_append.mp hx with hu | hu
      · exact (p.property.2.1 x hu (h x hb)).elim
      exact ⟨x,hu,hb⟩
    · rintro ⟨x,hx,hb⟩
      exact ⟨x,List.mem_append.mpr (.inr hx),hb⟩
  by_cases hB : ∃ x ∈ p.word v, B x
  · rw [ite_eq_left hB, ite_eq_left (he.mp hB)]
  · rw [ite_eq_right hB, ite_eq_right (mt he.mpr hB)]

theorem visit_eq (h : ∀ i, B i → A i) :
    visit G q a b B = enter G q a A (fun j r => visit G r j b B) := by
  unfold visit tested
  rw [Cut.supported _ (fun w hw => first G w hw h)]
  refine tsum_congr fun p => ?_
  simp_rw [mark_suffix h p]
  exact arrival_tested G q a b p.val.2 p.val.1 (mark B)

theorem visit_self (hq : 0 ≤ q) :
    visit G q a b A =
      enter G q a A (fun j r => ENNReal.ofReal (response G r j b)) := by
  unfold visit tested
  rw [Cut.supported _ (fun w hw => first G (A := A) (B := A) w hw (fun _ h => h))]
  refine tsum_congr fun p => ?_
  have he (v) : mark A (p.word v) = 1 := ite_eq_left
    ⟨p.val.2,List.mem_append.mpr (.inr List.mem_cons_self),p.property.1⟩
  simp_rw [he,one_mul]
  exact arrival_total G hq a b p.val.2 p.val.1

/-- Impossible entrances contribute zero, including prefixes whose
last alleged jump is not an edge of the given graph. -/
theorem compare (hq : 0 ≤ q) (ha : ¬ A a) (h : ∀ i, B i → A i)
    {c : ℝ≥0∞} {F : I → (I → ℝ) → ℝ≥0∞}
    (hle : ∀ j r, Entered G q A j r → c * visit G r j b B ≤ F j r) :
    c * visit G q a b B ≤ enter G q a A F := by
  rw [visit_eq G h,enter,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  by_cases hj : ∃ i, ¬ A i ∧ G.jump i p.val.2 ≠ 0
  · rw [← arrival_const_mul G _ _ _ _ _ (f := fun t => visit G (t 0) p.val.2 b B)
      ((visit_measurable G _ _ _).comp
      (show Measurable fun t : History I => t 0 from measurable_pi_apply 0))]
    exact arrival_mono G hq fun t ht ht' hr =>
      hle _ _ ⟨p.property.1,hj,ht,ht',fun i hi => hr i fun hu => p.property.2.1 i hu hi⟩
  · unfold visit
    rw [← arrival_tested]
    have hz (v : List I) : ordinary G q a b (p.val.1 ++ p.val.2 :: v) = 0 := by
      by_contra hn
      obtain ⟨x,hx,he⟩ := ordinary_last_step
        (show a ≠ p.val.2 from fun e => ha (e.symm ▸ p.property.1)) hn
      exact hj ⟨x,p.property.2.1 x hx,he⟩
    simp only [hz,mul_zero,tsum_zero]
    exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
