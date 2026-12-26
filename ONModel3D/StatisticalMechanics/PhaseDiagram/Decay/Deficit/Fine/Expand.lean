module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Point

/-! Expanding selected differences in absolute value preserves the other signed
differences. The resulting displacements are independent of the positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [DecidableEq ι] {A D T U V : Finset ι} {x z : ι → Site}

theorem alt_union (h : Disjoint A T) (f : Finset ι → ℝ) :
    alt (A ∪ T) f = alt A (fun U => alt T (fun V => f (U ∪ V))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [alt_empty]
  | @insert i A hi ih =>
    obtain ⟨hit,ha⟩ := disjoint_insert_left.mp h
    rw [insert_union,alt_insert (notMem_union.mpr ⟨hi,hit⟩),ih ha,alt_insert hi]
    refine alt_congr fun U _ => ?_
    simp only [alt_sub,insert_union]

/-- The displacement on the labels in a fixed set. -/
def move (z : ι → Site) (U : Finset ι) (i : ι) : Site :=
  if i ∈ U then z i else 0

theorem shifted_eq_add (x z : ι → Site) (U : Finset ι) :
    shifted x z U = x + move z U := by
  funext i
  by_cases hi : i ∈ U <;> simp [shifted,move,hi]

theorem shifted_twice (h : Disjoint U V) (x z : ι → Site) :
    shifted (shifted x z U) z V = shifted x z (U ∪ V) := by
  funext i
  by_cases hi : i ∈ U
  · simp [shifted,hi,disjoint_left.mp h hi]
  simp [shifted,hi]

theorem shifted_move (h : Disjoint U T) (V : Finset ι) (x z : ι → Site) :
    shifted (shifted x z U) (move z T) V = shifted x z (U ∪ (T ∩ V)) := by
  rw [← shifted_twice (h.mono_right inter_subset_left)]
  funext i
  by_cases hi : i ∈ T <;> simp [shifted,move,hi]

theorem Clear.shift {i : ι} {g : ℝ} (hc : Clear x z g i) (h : Disjoint U T) :
    Clear (shifted x z U) (move z T) g i := by
  intro V k hk n hn
  rw [shifted_move h]
  exact hc _ k hk n hn

variable {f : (ι → Site) → ℝ}

theorem mixed_move (T : Finset ι) (x z : ι → Site) :
    mixed T f x (move z T) = mixed T f x z := by
  refine alt_congr fun U hU => congrArg f ?_
  funext i
  by_cases hi : i ∈ U
  · simp [shifted,move,hi,hU hi]
  simp [shifted,hi]

/-- Expand the slots outside `T`, keeping the others together. -/
theorem mixed_split (ht : T ⊆ D) (x z : ι → Site) :
    mixed D f x z = alt (D \ T) fun U => mixed T f (shifted x z U) z := by
  have h := alt_union (A := D \ T) (T := T) sdiff_disjoint (fun U => f (shifted x z U))
  rw [sdiff_union_of_subset ht] at h
  refine h.trans (alt_congr fun U hU => alt_congr fun V hV => ?_)
  rw [shifted_twice (Disjoint.mono hU hV sdiff_disjoint)]

omit [DecidableEq ι] in
theorem exists_term {H : Finset ι} (g : Finset ι → ℝ) :
    ∃ U ⊆ H, |alt H g| ≤ 2^#H * |g U| := by
  obtain ⟨U,hU,h⟩ := exists_max_image H.powerset (fun U => |g U|)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact ⟨U,mem_powerset.mp hU,abs_alt_le fun V hv => h V (mem_powerset.mpr hv)⟩

theorem mixed_term (ht : T ⊆ D) (x z : ι → Site) :
    ∃ U ⊆ D \ T, |mixed D f x z| ≤ 2^#(D \ T) * |mixed T f (shifted x z U) z| := by
  rw [mixed_split ht]
  exact exists_term _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
