module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Change.Definition
import Mathlib.Tactic.Linarith

/-! A change of colour at nearby positions forces an active face of the centre cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open scoped Classical

variable {h x y : ℝ} {p : ℤ → Prop} {e : Bool}

private theorem line_iff (hx : |x| < 3*h/2) :
    line h p x ↔ (|x| ≤ h/2 → p 0) ∧ (h/2 ≤ x → p 1) ∧ (x ≤ -(h/2) → p (-1)) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  constructor
  · intro hp
    refine ⟨fun hc => hp 0 (by decide) (by decide) (by simpa using hc),
      fun h₁ => hp 1 (by decide) (by decide) ?_,fun h₂ => hp (-1) (by decide) (by decide) ?_⟩
    all_goals norm_num; exact abs_le.mpr ⟨by linarith,by linarith⟩
  rintro ⟨hc,hr,hl'⟩ i hi hi' hx'
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
  · apply hl'
    norm_num at hx'
    linarith [(abs_le.mp hx').2]
  · apply hc
    simpa using hx'
  apply hr
  norm_num at hx'
  linarith [(abs_le.mp hx').1]

theorem crossing (hh : 0 < h) (hx : |x| < 3*h/2) (hy : |y| < 3*h/2)
    (hd : |x-y| < h/4) (ha : line h p x) (hb : ¬ line h p y) :
    ∃ e : Bool, turn p e ∧ |x-(mark e:ℝ)*h/2| ≤ |x-y| := by
  obtain ⟨hc,hr,hl⟩ := (line_iff hx).mp ha
  rw [line_iff hy] at hb
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
  have plus : - (h/2) ≤ x → (x ≤ h/2 ∧ h/2 ≤ y ∧ ¬p 1) ∨
      (h/2 ≤ x ∧ y ≤ h/2 ∧ ¬p 0) → turn p true ∧ |x-(mark true:ℝ)*h/2| ≤ |x-y| := by
    intro hx' hh'
    simp only [mark,ite_true,Int.cast_one,one_mul,turn]
    rcases hh' with ⟨hx₀,hy₀,hp⟩|⟨hx₀,hy₀,hp⟩
    · exact ⟨fun e => hp (e.mp (hc (abs_le.mpr ⟨hx',hx₀⟩))),
        abs_sub_le_iff.mpr ⟨by linarith [abs_nonneg (x-y)],by linarith [neg_le_abs (x-y)]⟩⟩
    exact ⟨fun e => hp (e.mpr (hr hx₀)),
      abs_sub_le_iff.mpr ⟨by linarith [le_abs_self (x-y)],by linarith [abs_nonneg (x-y)]⟩⟩
  have minus : x ≤ h/2 → (-(h/2) ≤ x ∧ y ≤ -(h/2) ∧ ¬p (-1)) ∨
      (x ≤ -(h/2) ∧ -(h/2) ≤ y ∧ ¬p 0) → turn p false ∧ |x-(mark false:ℝ)*h/2| ≤ |x-y| := by
    intro hx' hh'
    norm_num [turn,mark]
    rcases hh' with ⟨hx₀,hy₀,hp⟩|⟨hx₀,hy₀,hp⟩
    · exact ⟨fun e => hp (e.mp (hc (abs_le.mpr ⟨hx₀,hx'⟩))),
        abs_le.mpr ⟨by linarith [abs_nonneg (x-y)],by linarith [le_abs_self (x-y)]⟩⟩
    exact ⟨fun e => hp (e.mpr (hl hx₀)),
      abs_le.mpr ⟨by linarith [neg_le_abs (x-y)],by linarith [abs_nonneg (x-y)]⟩⟩
  by_cases hp : p 0
  · by_cases hr' : h/2 ≤ y
    · have hk : ¬p 1 := fun h => hb ⟨fun _ => hp,fun _ => h,fun h => by linarith⟩
      exact ⟨true,plus (by linarith) (.inl ⟨le_of_not_gt fun h => hk (hr h.le),hr',hk⟩)⟩
    have hk : ¬p (-1) := fun h => hb ⟨fun _ => hp,fun hy' => (hr' hy').elim,fun _ => h⟩
    have hl' : y ≤ -(h/2) := le_of_not_gt fun h => hb
      ⟨fun _ => hp,fun hy' => (hr' hy').elim,fun hy' => (h.not_ge hy').elim⟩
    exact ⟨false,minus (by linarith) (.inl ⟨le_of_not_gt fun h => hk (hl h.le),hl',hk⟩)⟩
  rcases lt_or_ge x (h/2) with hx'|hx'
  · have hx₀ : x ≤ -(h/2) := le_of_not_gt fun h => hp (hc (abs_le.mpr ⟨h.le,hx'.le⟩))
    have hy₀ : -(h/2) ≤ y := le_of_not_gt fun h => hb
      ⟨fun h' => (h.not_ge (abs_le.mp h').1).elim,fun h' => by linarith,fun _ => hl hx₀⟩
    exact ⟨false,minus hx'.le (.inr ⟨hx₀,hy₀,hp⟩)⟩
  have hy₀ : y ≤ h/2 := le_of_not_gt fun h => hb
    ⟨fun h' => (h.not_ge (abs_le.mp h').2).elim,fun _ => hr hx',fun h' => by linarith⟩
  exact ⟨true,plus (by linarith) (.inr ⟨hx',hy₀,hp⟩)⟩

theorem face (hh : 0 < h) (hx : |x-(mark e:ℝ)*h/2| < h/4) (ht : turn p e) :
    line h p x ↔ 0 < (if decide (p 0) = e then (-1:ℝ) else 1)*(x-(mark e:ℝ)*h/2) := by
  cases e <;> simp only [turn,mark] at ht hx ⊢ <;> norm_num at hx ⊢
  · have hr : x < h/2 := by linarith [(abs_lt.mp hx).2]
    have hl : -(3*h/2) < x := by linarith [(abs_lt.mp hx).1]
    rw [line_iff (abs_lt.mpr ⟨hl,by linarith⟩),abs_le]
    by_cases hp : p 0
    · have he : ¬p (-1) := fun h => ht (iff_of_true hp h)
      simp [hp,he,hr.not_ge,hr.le]
      constructor <;> intro h <;> linarith
    have he : p (-1) := Classical.byContradiction fun h => ht (iff_of_false hp h)
    simp [hp,he,hr.not_ge,hr.le]
    constructor <;> intro h <;> linarith
  have hl : -(h/2) < x := by linarith [(abs_lt.mp hx).1]
  have hr : x < 3*h/2 := by linarith [(abs_lt.mp hx).2]
  rw [line_iff (abs_lt.mpr ⟨by linarith,hr⟩),abs_le]
  by_cases hp : p 0
  · have he : ¬p 1 := fun h => ht (iff_of_true hp h)
    simp [hp,he,hl.not_ge,hl.le]
  have he : p 1 := Classical.byContradiction fun h => ht (iff_of_false hp h)
  simp [hp,he,hl.not_ge,hl.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
