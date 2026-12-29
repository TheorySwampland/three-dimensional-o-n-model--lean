module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Change.Definition
import Mathlib.Tactic.Linarith

/-! The eight possible ends of the rectangular cut. An end is used
exactly at a change of colour along one of the four sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open Set

abbrev Tag := Bool × Bool × Bool

def point (w h : ℝ) (t : Tag) : ℂ :=
  if t.1 then ⟨(mark t.2.1:ℝ)*w, (mark t.2.2:ℝ)*h/2⟩
  else ⟨(mark t.2.2:ℝ)*w/2, (mark t.2.1:ℝ)*h⟩

def row (b : ℤ → ℤ → Prop) (t : Tag) : ℤ → Prop :=
  if t.1 then b (mark t.2.1) else (fun j => b j (mark t.2.1))

def active (b : ℤ → ℤ → Prop) (t : Tag) := turn (row b t) t.2.2

abbrev Key (b : ℤ → ℤ → Prop) := {t : Tag // active b t}

open scoped Classical in
theorem key_card (b : ℤ → ℤ → Prop) : Fintype.card (Key b) ≤ 8 := by
  apply (Fintype.card_le_of_injective (fun i : Key b => i.val) Subtype.val_injective).trans
  simp [Tag]

theorem mark_eq (i : Bool) : mark i = 1 ∨ mark i = -1 := by
  cases i <;> simp [mark]

theorem mark_abs {w : ℝ} (hw : 0 < w) (i : Bool) : |(mark i:ℝ)*w| = w := by
  rcases mark_eq i with he|he <;> simp [he,abs_of_pos hw]

private theorem distinct {s w : ℝ} (hw : s ≤ w)
    {i j : Bool} (h : i ≠ j) :
    s ≤ |(mark i:ℝ)*w-(mark j:ℝ)*w| := by
  rw [← sub_mul,abs_mul]
  have hm : |(mark i:ℝ)-mark j| = 2 := by
    cases i <;> cases j <;> first | contradiction | norm_num [mark]
  rw [hm]
  linarith only [hw,le_abs_self w,abs_nonneg w]

private theorem mixed {s w : ℝ} (hs : 0 < s) (hw : s ≤ w) (i j : Bool) :
    s/2 ≤ |(mark i:ℝ)*w-(mark j:ℝ)*w/2| := by
  have he := abs_sub_abs_le_abs_sub ((mark i:ℝ)*w) ((mark j:ℝ)*w/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mark_abs (hs.trans_le hw),
    mark_abs (hs.trans_le hw)] at he
  linarith only [he,hw]

private theorem short {s w : ℝ} (hw : s ≤ w) {e f : Bool} (he : e ≠ f) :
    s/2 ≤ |(mark e:ℝ)*w/2-(mark f:ℝ)*w/2| := by
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (distinct hw he) (by norm_num)

theorem separated {s w h : ℝ} (hs : 0 < s) (hw : s ≤ w) (hh : s ≤ h)
    {i j : Tag} (hn : i ≠ j) : s/2 ≤ ‖point w h i-point w h j‖ := by
  rcases i with ⟨a,i,e⟩
  rcases j with ⟨b,j,f⟩
  cases a <;> cases b
  · by_cases hi : i = j
    · subst j
      have he : e ≠ f := fun h => hn (by rw [h])
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      exact short hw he
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      exact (show s/2 ≤ s by linarith).trans (distinct hh hi)
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    exact mixed hs hh i f
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    exact mixed hs hw i f
  · by_cases hi : i = j
    · subst j
      have he : e ≠ f := fun h => hn (by rw [h])
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      exact short hh he
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      exact (show s/2 ≤ s by linarith).trans (distinct hw hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
