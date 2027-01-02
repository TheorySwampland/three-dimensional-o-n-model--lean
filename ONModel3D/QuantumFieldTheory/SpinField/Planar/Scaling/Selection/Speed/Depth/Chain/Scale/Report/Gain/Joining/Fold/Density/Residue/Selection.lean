module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
import Mathlib.Tactic.Positivity

/-! Uniformize a cutoff chosen on an arbitrary moving depth. A finite integer interval has a worst depth because increasing the cutoff preserves every witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Filter Finset Real
open Meet (window depth lower_depth PositiveScale)
open Meet.Weight (Room)
open scoped Classical

variable {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ}

private theorem worst (p : ℕ → ℕ → Prop) (hm : ∀ j a b, a ≤ b → p j a → p j b)
    (S : Finset ℕ) :
    ∃ i, (S.Nonempty → i ∈ S) ∧ ∀ L, p i L → ∀ j ∈ S, p j L := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨i,hi,hh⟩ := ih
    by_cases hs : S.Nonempty
    · by_cases h : ∀ L, p a L → p i L
      · refine ⟨a,fun _ => mem_insert_self _ _,fun L hL j hj => ?_⟩
        rcases mem_insert.mp hj with rfl | hj
        · exact hL
        exact hh L (h L hL) j hj
      push Not at h
      obtain ⟨n,hn,hm'⟩ := h
      refine ⟨i,fun _ => mem_insert_of_mem (hi hs),fun L hL j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact hm j n L (le_of_not_ge fun hx => hm' (hm i L n hx hL)) hn
      exact hh L hL j hj
    exact ⟨a,fun _ => mem_insert_self _ _,fun _ hL j hj => by
      rcases mem_insert.mp hj with rfl | hj
      · exact hL
      exact (hs ⟨j,hj⟩).elim⟩

theorem select (hw : PositiveScale l w) (hr : Room l w P N) {p : ℕ → ℕ → ℕ → Prop}
    (hm : ∀ s j a b, a ≤ b → p s j a → p s j b)
    (h : ∀ j : ℕ → ℕ, Tendsto j l atTop → (∀ᶠ s in l, j s ≤ N s) →
      ∃ L, ∀ᶠ s in l, p s (j s) L) :
    ∃ L, ∀ᶠ s in l, ∀ j ∈ Icc (depth w 1 s) (N s), p s j L := by
  choose i hi hh using fun s => worst (p s) (hm s) (Icc (depth w 1 s) (N s))
  have he : ∀ᶠ s in l, i s ∈ Icc (depth w 1 s) (N s) :=
    (hr.interior 1).mono fun s hs => hi s ⟨_,mem_Icc.mpr ⟨le_rfl,hs⟩⟩
  have ht : Tendsto i l atTop := tendsto_atTop_mono'
    l (he.mono fun _ hs => (mem_Icc.mp hs).1) (Whitney.Read.depth_top hw le_rfl)
  obtain ⟨L,hL⟩ := h i ht (he.mono fun _ hs => (mem_Icc.mp hs).2)
  exact ⟨L,hL.mono fun s hs => hh s L hs⟩

theorem inside (hw : PositiveScale l w) (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ s in l, depth w 1 s ≤ depth w D s :=
  hw.large.mono fun _ hs => Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (zero_le_one.trans hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
