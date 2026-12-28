module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Square
public import Mathlib.Data.Nat.Find

/-! # A finite covering estimate for exceptional squares -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset
open scoped Classical

/-- A square is discarded if its mass is at least one sixty-fourth of its area. -/
def Heavy (f : Field) (s : Finset Node) (z : Node) (l : ℕ) : Prop :=
  0 < l ∧ square z l ⊆ s ∧ (l : ℝ)^2 ≤ 64 * ∑ w ∈ square z l, f w

def bad (f : Field) (s : Finset Node) : Finset Node :=
  s.filter fun w => ∃ (z : Node) (l : ℕ), Heavy f s z l ∧ w ∈ square z l

variable {f : Field} {s : Finset Node} {z w : Node} {l m : ℕ}

theorem Heavy.subset (h : Heavy f s z l) : square z l ⊆ bad f s := by
  intro w hw
  exact mem_filter.mpr ⟨h.2.1 hw, z, l, h, hw⟩

private theorem Heavy.length (h : Heavy f s z l) : l ≤ s.card := by
  have hq := card_le_card h.2.1
  rw [card_square] at hq
  exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hq

private theorem enlarge (h : m ≤ l) (hi : ¬ Disjoint (square w m) (square z l)) :
    square w m ⊆ square (z.1-l, z.2-l) (3*l) := by
  obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp hi
  rw [mem_square] at hu hv
  intro x hx
  rw [mem_square] at hx ⊢
  dsimp only
  omega

theorem card_bad (f : Field) (s : Finset Node) (hf : ∀ w ∈ s, 0 ≤ f w) :
    ((bad f s).card : ℝ) ≤ 576 * ∑ w ∈ s, f w := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases (bad f s).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he, card_empty, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg hf)
    obtain ⟨_,z₀,l₀,h₀,_⟩ := mem_filter.mp hx
    let P (m : ℕ) := ∃ u, Heavy f s u m
    let l := Nat.findGreatest P s.card
    obtain ⟨z,hz⟩ : P l := Nat.findGreatest_spec h₀.length ⟨z₀,h₀⟩
    have hl (w : Node) (m : ℕ) (hw : Heavy f s w m) : m ≤ l :=
      Nat.le_findGreatest hw.length ⟨w,hw⟩
    have hn : (square z l).Nonempty :=
      ⟨z, mem_square.mpr (by have := hz.1; omega)⟩
    have hr := ih _ (sdiff_ssubset hz.2.1 hn) (fun y hy => hf y (mem_sdiff.mp hy).1)
    have hu : bad f s ⊆ square (z.1-l,z.2-l) (3*l) ∪ bad f (s \ square z l) := by
      intro y hy
      obtain ⟨_,w,m,hw,hy'⟩ := mem_filter.mp hy
      by_cases hd : Disjoint (square w m) (square z l)
      · have hh : Heavy f (s \ square z l) w m := by
          refine ⟨hw.1, ?_, hw.2.2⟩
          intro v hv
          exact mem_sdiff.mpr ⟨hw.2.1 hv,disjoint_left.mp hd hv⟩
        exact mem_union_right _ (hh.subset hy')
      · exact mem_union_left _ (enlarge (hl w m hw) hd hy')
    have hc := (card_le_card hu).trans (card_union_le _ _)
    rw [card_square] at hc
    have ha := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at ha
    rw [← sum_sdiff hz.2.1]
    nlinarith only [ha, hr, hz.2.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
