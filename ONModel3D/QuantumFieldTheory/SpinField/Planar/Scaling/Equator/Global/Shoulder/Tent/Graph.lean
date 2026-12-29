module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Tent.Node
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # One Borel graph for both arms of a corrected polygon -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Tent

open Set Filter
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

def graph (f : ℝ → ℝ) (L d M x u : ℝ) :=
  if h : |u-x| < d then
    piece f L d M x (Classical.choose (locate (abs_nonneg _) h))
      (if x ≤ u then 1 else -1) u
  else 0

theorem graph_outside (hu : d ≤ |u-x|) : graph f L d M x u = 0 :=
  dite_eq_right hu.not_gt

theorem graph_eq (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1)
    (hu : σ*(u-x) ∈ Ico (node d j) (node d (j+1))) :
    graph f L d M x u = piece f L d M x j σ u := by
  have hp := (node_nonneg hd j).trans hu.1
  have hs : σ*(u-x) = |u-x| := by
    rw [← abs_of_nonneg ((node_nonneg hd j).trans hu.1),abs_mul]
    rcases hσ with rfl|rfl <;> simp
  rw [hs] at hu
  have hb := hu.2.trans (node_lt hd _)
  rw [graph,dite_eq_left hb,unique_node hd (Classical.choose_spec (locate (abs_nonneg _) hb)) hu]
  by_cases hz : x = u
  · subst u
    have hj := unique_node hd hu
      (show |x-x| ∈ Ico (node d 0) (node d (0+1)) from by
        simp only [sub_self,abs_zero,node_zero]
        exact ⟨le_rfl,by simpa only [node_zero] using node_strict hd (Nat.zero_lt_succ 0)⟩)
    simp only [hj,piece,node_zero,mul_zero,add_zero,Chord.line_left]
  have he : (if x ≤ u then (1:ℝ) else -1) = σ := by
    rcases hσ with rfl|rfl
    · exact ite_eq_left (by linarith only [hp])
    exact ite_eq_right (fun hh => hz (le_antisymm hh (by linarith only [hp])))
  rw [he]

theorem measurable_piece (f : ℝ → ℝ) (L d M x : ℝ) (j : ℕ) (σ : ℝ) :
    Measurable (piece f L d M x j σ) := by
  unfold piece Chord.line
  exact measurable_const.add (measurable_const.mul (measurable_id.sub_const _))

theorem measurable_graph (f : ℝ → ℝ) (L d M x : ℝ) : Measurable (graph f L d M x) := by
  by_cases hd : 0 < d
  · intro S hS
    let band (j : ℕ) (σ : ℝ) :=
      (fun u => σ*(u-x)) ⁻¹' Ico (node d j) (node d (j+1)) ∩ (piece f L d M x j σ ⁻¹' S)
    have hm (j : ℕ) (σ : ℝ) : MeasurableSet (band j σ) :=
      (((measurable_id.sub_const x).const_mul σ) measurableSet_Ico).inter
        (measurable_piece f L d M x j σ hS)
    have he : graph f L d M x ⁻¹' S =
        ({u : ℝ | d ≤ |u-x|} ∩ (fun _ : ℝ => (0:ℝ)) ⁻¹' S) ∪
        ⋃ j, band j 1 ∪ band j (-1) := by
      ext u
      constructor
      · intro h
        change graph f L d M x u ∈ S at h
        by_cases hu : |u-x| < d
        · obtain ⟨j,σ,hσ,hi⟩ := exists_piece hd hu
          rw [graph_eq hd hσ hi] at h
          right
          refine mem_iUnion.mpr ⟨j,?_⟩
          rcases hσ with rfl|rfl
          · exact .inl ⟨hi,h⟩
          exact .inr ⟨hi,h⟩
        rw [graph_outside (not_lt.mp hu)] at h
        exact .inl ⟨not_lt.mp hu,h⟩
      intro h
      change graph f L d M x u ∈ S
      rcases h with ⟨hu,h⟩|h
      · rw [graph_outside hu]; exact h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      rcases hj with ⟨hi,h⟩|⟨hi,h⟩
      · rw [graph_eq (j := j) (σ := 1) hd (.inl rfl) hi]; exact h
      rw [graph_eq (j := j) (σ := -1) hd (.inr rfl) hi]; exact h
    rw [he]
    exact ((isClosed_le continuous_const (continuous_id'.sub continuous_const).abs).measurableSet.inter
      (measurable_const hS)).union (MeasurableSet.iUnion fun j => (hm j 1).union (hm j (-1)))
  have hz : graph f L d M x = fun _ => 0 :=
    funext fun u => graph_outside ((le_of_not_gt hd).trans (abs_nonneg _))
  rw [hz]
  exact measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Tent
end
