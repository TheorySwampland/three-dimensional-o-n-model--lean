module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Tail

/-! Read the retained mass using strict words. A nonzero term
inherits all spatial restrictions of an ordinary path. An antitone
clock can only increase as the squared radii are consumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Choose

variable {I E : Type}

private def beforeEnd (b : I) : Entry (· = b) ≃ {w : List I // ∀ i ∈ w, i ≠ b} where
  toFun p := ⟨p.val.1,p.property.2.1⟩
  invFun u := ⟨(u.val,b),rfl,u.property,fun _ _ => trivial⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.property.1.symm)
  right_inv _ := rfl

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A : I → Prop} {d : (I → ℝ) → ℝ} {ε : ℝ}

theorem kept_eq (q : I → ℝ) (a b : I) (A : I → Prop) (d : (I → ℝ) → ℝ) (ε : ℝ) :
    Loss.kept G q a b A d ε = ∑' w, mark A w * stopped G q a b d ε w := by
  have hs (w : List I) (hw : mark A w * stopped G q a b d ε w ≠ 0) : ∀ i ∈ w, i ≠ b := by
    by_contra hn
    exact hw (by rw [stopped,ite_eq_right hn,mul_zero])
  rw [← tsum_subtype_eq_of_support_subset (s := {w : List I | ∀ i ∈ w, i ≠ b}) (fun w hw => hs w hw)]
  rw [Loss.kept]
  refine Eq.trans ?_ ((beforeEnd b).tsum_eq (fun u => mark A u.val * stopped G q a b d ε u.val))
  refine tsum_congr fun p => ?_
  change _ = mark A p.val.1 * stopped G q a b d ε p.val.1
  rw [stopped, ite_eq_left p.property.2.1, p.property.1]

theorem stopped_valid {w : List I} (hs : stopped G q a b d ε w ≠ 0) : ∀ i ∈ w, i ≠ b := by
  by_contra hn
  exact hs (by rw [stopped,ite_eq_right hn])

theorem stopped_path (hq : 0 ≤ q) {w : List I} (hs : stopped G q a b d ε w ≠ 0) :
    ∃ v : List I, ordinary G q a b (w ++ b :: v) ≠ 0 := by
  by_contra! hn
  have hu : stopped G q a b d ε w ≤ ∑' v, ordinary G q a b (w ++ b :: v) := by
    rw [stopped, ite_eq_left (stopped_valid G hs),arrival_total G hq]
    refine arrival_mono G hq fun t _ _ _ => ?_
    split
    · exact le_rfl
    · exact zero_le
  simp only [hn,tsum_zero] at hu
  exact hs (le_antisymm hu zero_le)

theorem kept_budget (hq : 0 ≤ q) (ha : ¬ A b) (hd : Antitone d) (a : I) (ε : ℝ) :
    Loss.kept G q a b A d ε ≤ if d q ≤ ε then reach G q a b A else 0 := by
  split
  · exact Loss.kept_le G hq _ ha _ _
  · rename_i hn
    unfold Loss.kept
    have hz (p : Entry (· = b)) :
        arrival G q a p.val.2 p.val.1 (fun t =>
          if d (t 0) ≤ ε then ENNReal.ofReal (response G (t 0) p.val.2 b) else 0) = 0 := by
      apply le_antisymm _ zero_le
      refine le_trans (arrival_mono G hq (k := fun _ => 0) ?_) ?_
      · intro t _ hu _
        exact (ite_eq_right (fun h => hn ((hd hu).trans h))).le
      · simp [arrival]
    simp only [hz,mul_zero,tsum_zero,le_refl]

theorem suffix_le (hq : 0 ≤ q) (ha : ¬ A b) (hd : Antitone d) (a : I) (ε : ℝ) :
    (∑' v, mark A (a::v) * stopped G q a b d ε (a::v)) ≤
      if d q ≤ ε then reach G q a b A else 0 := by
  refine le_trans ?_ (kept_budget G hq ha hd a ε)
  rw [kept_eq]
  exact tsum_comp_le_tsum_of_injective (show Function.Injective (List.cons a) from
    fun _ _ he => (List.cons.inj he).2) (fun w => mark A w * stopped G q a b d ε w)

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
