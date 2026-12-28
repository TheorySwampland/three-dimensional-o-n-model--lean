module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Replace

/-! Construct the two actual screens in the same ambient resampling
region and locate the parent away from the previous true record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry
open NonGaussian (betaChi)
open Trial.Magnetic (Tag old labels fresh localH)
open Trial.Substitute (Comparison Generated remain Screen Frame Background Setting)
open LayerBridge.Surface (InRegion)

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

theorem parent_clear (hw : 1/g.width ≤ N^t.β) :
    Disjoint (t.parent q.o q.i) (J ∪ q.L) :=
  disjoint_union_right.mpr
    ⟨(t.clear_pins g J).symm.mono_left (q.inside_parent hw),q.exact_outside.symm⟩

theorem clear_Z (hw : 1/g.width ≤ N^t.β) : Disjoint q.Z (J ∪ q.L) :=
  (q.parent_clear hw).mono_left (t.wall_child q.o (q.i+1))

theorem clear_T (hw : 1/g.width ≤ N^t.β) : Disjoint q.T (J ∪ q.L ∪ q.Z) :=
  disjoint_union_right.mpr ⟨(q.parent_clear hw).mono_left (t.inset_parent q.o q.i),
    t.outer_clear q.o q.i⟩

theorem domain (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V) :
    q.T ⊆ V \ (J ∪ q.L ∪ q.Z) :=
  subset_sdiff.mpr ⟨(q.inside_T hw).trans (subset_union_right.trans
    (subset_union_left.trans hv)),q.clear_T hw⟩

theorem boundary : neighborhood q.T \ q.T ⊆ q.Z :=
  fun _ hx => (mem_union.mp (inset_boundary _ _ (mem_sdiff.mp hx).1)).resolve_right
    (mem_sdiff.mp hx).2

theorem enclosed (K : Finset Site) : neighborhood q.T \ q.T ⊆ K ∪ q.L ∪ q.Z :=
  q.boundary.trans subset_union_right

theorem clear_Q (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J)) :
    q.Q ⊆ V \ (J ∪ q.L ∪ q.Z ∪ P) :=
  subset_sdiff.mpr ⟨q.bounded.trans ((q.domain hw hv).trans sdiff_subset),
    disjoint_union_right.mpr ⟨(q.clear_T hw).mono_left q.bounded,
      hp.symm.mono_left (q.inside_Q hw)⟩⟩

def outerScreen (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J)) : Screen V P q.Z q.A where
  V := q.T
  cover := (q.domain hw hv).trans sdiff_subset
  wall := (q.inside_Z hw).trans (subset_union_right.trans (subset_union_left.trans hv))
  boundary := inset_boundary _ _
  outside := hp.mono_right (q.inside_T hw)
  split _ hj := q.outer_split hj ((q.inside_A hw _ hj).trans
    (subset_union_right.trans (subset_union_left.trans hv)))


def innerScreen (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J)) : Screen V P q.Q q.A where
  V := t.chamber q.o q.i
  cover := (t.chamber_inset q.active q.selected).trans ((q.domain hw hv).trans sdiff_subset)
  wall := (q.clear_Q hw hv hp).trans sdiff_subset
  boundary := halo_boundary _ _
  outside := hp.mono_right ((t.chamber_inset q.active q.selected).trans (q.inside_T hw))
  split _ hj := q.inner_split hj ((q.inside_A hw _ hj).trans
    (subset_union_right.trans (subset_union_left.trans hv)))

theorem reads_old (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J)) :
    Trial.Magnetic.Inside (q.innerScreen hw hv hp).V (old (truth q.F)) :=
  Trial.Magnetic.inside_truth.mpr (t.wall_chamber q.o q.i)

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
