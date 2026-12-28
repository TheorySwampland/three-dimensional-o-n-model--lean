module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Graph

/-! The zero-net-charge part of a positive-field state inherits both
exchange inequalities, with constants independent of the field, the
set of labels and the placement of the labels in the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open Filter NonGaussian Threshold StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay
open PhaseDiagram.Threshold (Side project)
open PhaseDiagram.Decay.Product.Swap
open Trail (word_limit word_nonneg)
open scoped Topology

variable {I : Type} {h : ℝ}

/-- Restrict to the neutral sector after placing the labels. -/
def balanced (h : ℝ) (p : I → Site) (P M : Multiset I) :=
  if P.card = M.card then Growth.table 0 1 (state h) (P.map p) (M.map p) else 0

theorem nonneg (hh : 0 < h) (p : I → Site) (P M : Multiset I) :
    0 ≤ balanced h p P M := by
  unfold balanced
  exact ite_nonneg (word_nonneg hh _ _) le_rfl

theorem flip (h : ℝ) (p : I → Site) (P M : Multiset I) :
    balanced h p P M = balanced h p M P := by
  rw [balanced,balanced,Growth.table_flip]
  by_cases he : P.card = M.card
  · rw [ite_eq_left he,ite_eq_left he.symm]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]

theorem empty (h : ℝ) (p : I → Site) : balanced h p 0 0 = 1 := by
  simp [balanced]

theorem unbalanced (h : ℝ) (p : I → Site) (P M : Multiset I) (hc : P.card ≠ M.card) :
    balanced h p P M = 0 := ite_eq_right hc

def finite (hh : 0 < h) (p : I → Site) (L : Side) (P M : Multiset I) :=
  let g := (rotor L hh.le).graph
  siteTable g.left g.right g.coupling (N := 2) 0 1
    (P.map (some ∘ (project L ∘ p))) (M.map (some ∘ (project L ∘ p)))

theorem finite_limit (hh : 0 < h) (p : I → Site) (P M : Multiset I) :
    Tendsto (fun L => finite hh p L P M) atTop (𝓝 (balanced h p P M)) := by
  simp only [finite,rotor_eq,balanced]
  split
  · simpa only [Trail.word,Multiset.map_map,Function.comp_def] using
      word_limit hh (P.map p) (M.map p)
  · exact tendsto_const_nhds

variable [DecidableEq I]

theorem multiple (hh : 0 < h) (p : I → Site) : Multiple (balanced h p) := by
  refine Multiple.limit (F := finite hh p) (Eventually.of_forall fun L => ?_)
    (finite_limit hh p)
  let g := (rotor L hh.le).graph
  exact graph_multiple (u := g.left) (v := g.right) (some ∘ (project L ∘ p))
    (by decide) g.nonneg

theorem pair (hh : 0 < h) (p : I → Site) : Pair (balanced h p) := by
  refine Pair.limit (F := finite hh p) (Eventually.of_forall fun L => ?_)
    (finite_limit hh p)
  let g := (rotor L hh.le).graph
  exact graph_pair (u := g.left) (v := g.right) (some ∘ (project L ∘ p))
    (by decide) g.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
