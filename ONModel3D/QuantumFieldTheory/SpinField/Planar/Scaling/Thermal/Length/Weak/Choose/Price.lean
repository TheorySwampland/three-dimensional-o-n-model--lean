module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Budget

/-! The first-approach reading of a nonnegative continuation. The
selection at that approach depends only on the strict spatial prefix.
On the actual field branch a hit is always read before reaching the
field vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Choose

variable {I E α : Type} (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)

def flag (z : α) (w : List I) : ℝ≥0∞ := if eligible Z f A Q z w then 1 else 0

def select (u : List I) : ℝ≥0∞ := if total Z f A u < Q then 1 else 0

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)

def bill (q : I → ℝ) (a b : I) (z : α) (F : I → (I → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : Cut (A z) (· ≠ b), select Z f A Q p.val.1 *
    arrival G q a p.val.2 p.val.1 (fun h => F p.val.2 (h 0))

variable {Z f A Q G} {z : α} {q : I → ℝ} {a b : I} {B : I → Prop}
    {d : (I → ℝ) → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem flag_at (p : Cut (A z) (· ≠ b)) (v : List I) :
    flag Z f A Q z (p.word v) = select Z f A Q p.val.1 := by
  let p' : Entry (A z) :=
    ⟨p.val,p.property.1,p.property.2.1,fun _ _ => trivial⟩
  exact if_congr (eligible_at (Z := Z) (f := f) (Q := Q) p' v) rfl rfl

omit [Fintype I] [DecidableEq I] in
private theorem mark_tail (p : Cut (A z) (· ≠ b)) (h : ∀ i, B i → A z i) (v : List I) :
    mark B (p.word v) = mark B (p.val.2::v) := by
  unfold mark
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨i,hi,he⟩
    rcases List.mem_append.mp hi with hu|hu
    · exact (p.property.2.1 i hu (h i he)).elim
    · exact ⟨i,hu,he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,List.mem_append.mpr (.inr hi),he⟩

theorem contribution (G : Bridge.Graph I E) (hq : 0 ≤ q) (a : I)
    (hb : ¬ B b) (hB : ∀ i, B i → A z i) (hd : Measurable d) (ha : Antitone d) (ε : ℝ) :
    (∑' w, flag Z f A Q z w * (mark B w * stopped G q a b d ε w)) ≤
      bill Z f A Q G q a b z (fun j r => if d r ≤ ε then reach G r j b B else 0) := by
  have hs (w : List I) (hw : flag Z f A Q z w * (mark B w * stopped G q a b d ε w) ≠ 0) :
      Height.First (A z) (· ≠ b) w := by
    have ht : ∃ i ∈ w, B i := by
      by_contra hn
      exact hw (by rw [mark,ite_eq_right hn,zero_mul,mul_zero])
    obtain ⟨i,hi,he⟩ := ht
    exact Height.first_of_forall hi (hB i he)
      (stopped_valid G (right_ne_zero_of_mul (right_ne_zero_of_mul hw)))
  rw [Cut.supported _ hs]
  refine tsum_le_tsum fun p => ?_
  let W (v : List I) (t : History I) := stopped G (t 0) p.val.2 b d ε (p.val.2::v)
  have hm (v) : Measurable (W v) :=
    (stopped_measurable G _ _ hd _ _).comp
      (show Measurable (fun t : History I => t 0) from measurable_pi_apply 0)
  have he (v : List I) :
      mark B (p.word v) * stopped G q a b d ε (p.word v) =
        arrival G q a p.val.2 p.val.1 (fun t => mark B (p.val.2::v) * W v t) := by
    rw [mark_tail p hB, Cut.word, stopped_join G _ _ _ _ _ _ p.property.2.2 v,
      arrival_const_mul G _ _ _ _ _ (hm v)]
  simp_rw [flag_at p,he]
  rw [ENNReal.tsum_mul_left,← arrival_tsum G q a p.val.2 p.val.1
    (F := fun v t => mark B (p.val.2::v) * W v t) (fun v => (hm v).const_mul _)]
  exact mul_le_mul_right (arrival_mono G hq fun t ht _ _ => suffix_le G ht hb ha _ _) _

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
