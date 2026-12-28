module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Filter

/-! The two budgets in `twoleg/grid.md` (8), on the same selected
prefix weights. The ghost is deleted from the prefixes of both.
The field is restored only for the tested suffix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Choose

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (q : I → ℝ) (b : I) (B : α → I → Prop) (d : (I → ℝ) → ℝ) (ε : ℝ)

def suffix (z : α) (j : I) (r : I → ℝ) : ℝ≥0∞ :=
  let u := Function.update r b (q b)
  if d u ≤ ε then reach G u j b (B z) else 0

theorem suffix_measurable (hd : Measurable d) (z : α) (j : I) :
    Measurable (suffix G q b B d ε z j) := by
  have he : Measurable (fun r => if d r ≤ ε then reach G r j b (B z) else 0) :=
    Measurable.ite (measurableSet_le hd measurable_const)
      (reach_measurable G j b (B z)) measurable_const
  exact he.comp (update_continuous q b).measurable

variable {G q b B d ε} {a : I} {Z : Finset α} {f : α → ℝ} {A : α → I → Prop}
    {Q C : ℝ} {T : I → Prop} {u : I → ℝ}

theorem draw_lower (hq : 0 ≤ q) (hu : 0 ≤ u) (hU : u ≤ 1)
    (ht : ∀ i, i ≠ b → u i = 1) (hC : 0 ≤ C) (hf : ∀ z, 0 ≤ f z)
    (hd : Measurable d) (ha : Antitone d) (hb : ∀ z, ¬ B z b)
    (hs : ∀ z i, B z i → A z i)
    (hw : ∀ w, stopped G q a b d ε w ≠ 0 → (∃ y ∈ w, T y) →
      Q ≤ C * ∑ z ∈ useful Z f A Q B w, f z) :
    ENNReal.ofReal Q * Loss.kept G q a b T d ε ≤
      ENNReal.ofReal C * draw Z f A Q G (u*q) a b (suffix G q b B d ε) := by
  refine (bill_lower G hq hC hf hd ha hb hs hw).trans (mul_le_mul_right ?_ _)
  exact Finset.sum_le_sum fun z _ => mul_le_mul_right (erase_bill G hq hu hU ht a Z f A Q z
    (F := fun j r => if d r ≤ ε then reach G r j b (B z) else 0)
    (fun j => Measurable.ite (measurableSet_le hd measurable_const)
      (reach_measurable G j b (B z)) measurable_const)) _

def row {D : Type} (G : Bridge.Graph I E) (T : Finset D) (P : D → I) (_ : α) (j : I)
    (r : I → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ T, ENNReal.ofReal (response G r j (P i))

omit [DecidableEq I] in
theorem row_measurable {D : Type} (G : Bridge.Graph I E) (T : Finset D) (P : D → I)
    (z : α) (j : I) : Measurable (row G T P z j) :=
  Finset.measurable_sum T fun i _ => (continuous_response G j (P i)).measurable.ennreal_ofReal

theorem draw_upper {D : Type} (G : Bridge.Graph I E) (hq : 0 ≤ q) (a b : I) (hf : ∀ z, 0 ≤ f z)
    {M : ℝ} (hm : ∀ w : List I, (∑ z ∈ picked Z f A Q w, f z) ≤ M)
    (T : Finset D) (P : D → I) :
    draw Z f A Q G q a b (row G T P) ≤
      ENNReal.ofReal M * ENNReal.ofReal (∑ i ∈ T, response G q a (P i)) := by
  let F (i : D) (_ : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j (P i))
  have h (i z j) : Measurable (F i z j) :=
    (continuous_response G j (P i)).measurable.ennreal_ofReal
  change draw Z f A Q G q a b (fun z j r => ∑ i ∈ T, F i z j r) ≤ _
  rw [draw_sum Z f A Q G q a b T h,ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bill_budget G hq a b (P i) hf hm

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
