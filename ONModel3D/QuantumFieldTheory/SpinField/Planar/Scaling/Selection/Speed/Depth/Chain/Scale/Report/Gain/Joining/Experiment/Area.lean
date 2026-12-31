module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Ancestry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Family

/-! Choose the finite planar chart before taking a limit. Descending one
level enlarges the required box by exactly one block product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

namespace Layout

def Area (L : Layout m) : ℕ → ℕ → Prop
  | 0, N => box N ⊆ L.leaf
  | i+1, N => L.Around i N ∧ Area L i (combine N m)

namespace Area

theorem root (h : L.Area i N) (hz : z ∈ box N) : (i,z) ∈ L.nodes := by
  cases i with
  | zero => exact (L.base z).mpr (h hz)
  | succ i => exact (h.1 _ hz).1

theorem regular (h : L.Area n N) (hi : i ≤ n)
    (hz : (index 0 m)^[n-i] z ∈ box N) : L.Regular i z := by
  induction n generalizing N with
  | zero =>
    exact fun _ he => by omega
  | succ n ih =>
    by_cases he : i = n+1
    · subst i
      rw [Nat.sub_self,Function.iterate_zero_apply] at hz
      exact L.regular_around h.1 hz
    have hi' : i ≤ n := by omega
    refine ih h.2 hi' ?_
    rw [← index_iff]
    rwa [show n+1-i = n-i+1 by omega,Function.iterate_succ_apply'] at hz

theorem immediate (h : L.Area (i+1) N) (hz : z ∈ box N) (d : ↥(box m)) :
    ∃ hu : (i,child m z d) ∈ L.nodes,
      Below L (.inr ⟨(i+1,z),h.root hz⟩) (.inr ⟨(i,child m z d),hu⟩) := by
  have hw : child m z d ∈ box (combine N m) := by
    rw [← index_iff,mem_tile.mp (child_mem _ _ _)]
    exact hz
  refine ⟨(show L.Area i (combine N m) from h.2).root hw,?_⟩

  refine (Below.daughter (L := L) ⟨(i+1,z),h.root hz⟩ d).trans ?_
  have ha := (h.1 _ hz).2 d
  have hg : daughter L ⟨(i+1,z),h.root hz⟩ d =
      .inr ⟨(i,child m z d),(show L.Area i (combine N m) from h.2).root hw⟩ :=
    congrArg Sum.inr (Subtype.ext (Prod.ext rfl ha))
  rw [hg]
  exact Below.self _ _

theorem descendants (h : L.Area (i+k+1) N) (hz : z ∈ box N) (d : ↥(box (extent m k))) :
    ∃ hu : (i,child (extent m k) z d) ∈ L.nodes,
      Below L (.inr ⟨(i+k+1,z),h.root hz⟩) (.inr ⟨(i,child (extent m k) z d),hu⟩) := by
  induction k generalizing N z with
  | zero => exact h.immediate hz d
  | succ k ih =>
    obtain ⟨⟨a,e⟩,rfl⟩ := (grid m (extent m k)).surjective d
    have hw : child m z a ∈ box (combine N m) := by
      rw [← index_iff,mem_tile.mp (child_mem _ _ _)]
      exact hz
    obtain ⟨_,ha⟩ := h.immediate hz a
    obtain ⟨hu,hv⟩ := ih h.2 hw e
    rw [child_child] at hu
    refine ⟨hu,ha.trans ?_⟩
    simpa only [child_child,extent] using! hv

end Area

end Layout

open Growth.Private (Frame)
open Recovery.Letter (Word)
open StatisticalMechanics MeasureTheory

theorem Family.Expands.area {ι B : Type} [Fintype B] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {f : Family ι B ν m} {l : Filter ι} (h : f.Expands l) (n N : ℕ) :
    ∀ᶠ x in l, (f.layout x).Area n N := by
  induction n generalizing N with
  | zero => exact h.base N
  | succ n ih => exact (h.layers n N).and (ih _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
