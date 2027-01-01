module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift


/-! Uniformize a statement about arbitrary moving positions by selecting a violating position wherever one exists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

open Filter Meet
open Meet.Trajectory (Position)
open scoped Classical

variable {l g : Filter ℕ} {a : ℕ → ℝ}

theorem select (ha : PositiveScale l a) (B : ℕ) {P : ℕ → ℤ → Prop}
    (h : ∀ i : Position l a, ∀ᶠ s in l, P s (i.val s)) :
    ∀ᶠ s in l, ∀ z : ℤ, (z.natAbs:ℝ) ≤ B*window a s → P s z := by
  let bad (s : ℕ) (z : ℤ) := (z.natAbs:ℝ) ≤ B*window a s ∧ ¬ P s z
  let i (s : ℕ) := if e : ∃ z, bad s z then e.choose else 0
  have hi (s : ℕ) (e : ∃ z, bad s z) : bad s (i s) := by
    rw [show i s = e.choose from dite_eq_left e]
    exact e.choose_spec
  have hs : ∀ᶠ s in l, ((i s).natAbs:ℝ) ≤ B*window a s := by
    filter_upwards [ha.large] with s hs
    by_cases e : ∃ z, bad s z
    · exact (hi s e).1
    rw [show i s = 0 from dite_eq_right e,Int.natAbs_zero,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs)
  filter_upwards [h ⟨i,B,Nat.cast_nonneg _,hs⟩] with s h' z hz
  exact Classical.byContradiction fun hn => (hi s ⟨z,hz,hn⟩).2 h'

theorem shift (ha : PositiveScale l a) (B : ℕ)
    (ht : ∀ i : Position l a, Tendsto (fun s => move (i.val s) s) l g)
    {P : ℕ → Prop} (h : ∀ᶠ n in g, P n) :
    ∀ᶠ s in l, ∀ z : ℤ, (z.natAbs:ℝ) ≤ B*window a s → P (move z s) :=
  select ha B (P := fun s z => P (move z s)) fun i => (ht i).eventually h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
