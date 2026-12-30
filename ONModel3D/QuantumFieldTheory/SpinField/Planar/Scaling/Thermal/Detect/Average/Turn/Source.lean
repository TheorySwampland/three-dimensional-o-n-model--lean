module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Replace

/-! A common true support for all non-Gaussian records in a visit, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics Scale Budget.Geometry

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid β ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}

theorem generate {U : Finset Site} (q : t.Visit U) (J P : Finset Site) (D : Finset White.Tag) :
    Trial.Substitute.Generated (q.sources J P) D
      (Trial.Magnetic.old (truth P) ∪ (Trial.Magnetic.labels (White.labels (J ∪ q.L) D) q.A ∪ Trial.Magnetic.old (truth q.F))) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp [Trial.Magnetic.labels,Trial.Magnetic.fresh,White.labels,truth] at hx
    simp only [sources,mem_union]
    tauto
  · intro j hj
    simpa [Trial.Magnetic.labels,Trial.Magnetic.fresh,White.labels,truth] using hj
  intro j hj
  have ha : j ∈ q.A := by simpa [Trial.Magnetic.labels,Trial.Magnetic.old] using hj
  exact fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨j,ha,hx⟩)

variable {g : Gap c R S} (q : t.Visit (t.U g J))

theorem inside_parent (hw : 1/g.width ≤ N^t.β) :
    t.parent q.o q.i ⊆ t.W g J :=
  t.covers_parent g hw q.active q.ω q.b

theorem inside_Z (hw : 1/g.width ≤ N^t.β) : q.Z ⊆ t.W g J :=
  t.wall_subset g hw q.ω q.b q.active

theorem inside_T (hw : 1/g.width ≤ N^t.β) : q.T ⊆ t.W g J :=
  (t.inset_parent q.o q.i).trans (q.inside_parent hw)

theorem inside_Q (hw : 1/g.width ≤ N^t.β) : q.Q ⊆ t.W g J :=
  q.bounded.trans (q.inside_T hw)

theorem inside_F (hw : 1/g.width ≤ N^t.β) : q.F ⊆ t.W g J :=
  t.wall_subset g hw q.ω q.b q.active.le

theorem inside_L (hw : 1/g.width ≤ N^t.β) : q.L ⊆ t.W g J := by
  intro x hx
  obtain ⟨a,_,ha⟩ := q.mem_L.mp hx
  exact t.wall_subset g hw q.ω a ((q.levels a).2.trans q.active) ha

theorem inside_A (hw : 1/g.width ≤ N^t.β) : ∀ j ∈ q.A, j.2.1 ⊆ t.W g J := by
  intro j hj
  obtain ⟨a,ha,rfl⟩ := q.mem_A.mp hj
  exact t.covers_all g hw ((q.mem_stopped.mp ha).2.trans_le
    ((q.levels a).2.trans q.active)) q.ω a

theorem sources_inside (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V) :
    q.sources J P ⊆ V := by
  have hm := subset_union_right.trans (subset_union_left.trans hv)
  refine union_subset (union_subset (union_subset (subset_union_right.trans hv)
    ((union_subset_union (Subset.refl _) (q.inside_L hw)).trans (subset_union_left.trans hv)))
    ((q.inside_F hw).trans hm)) ?_
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact hm (q.inside_A hw _ hj hx)

theorem sources_clear (hw : 1/g.width ≤ N^t.β) (hp : Disjoint P (t.W g J)) :
    ∀ x ∈ q.cut, Disjoint (q.sources J P) (move x (box (t.reopen q.i + 1))) := by
  intro x hx
  have he := t.reopen_cover g hw q.active q.selected hx
  refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hp.mono_right he,disjoint_union_left.mpr
      ⟨(t.clear_pins g J).mono_right he,t.shield_restoration q.space q.exact_shield hx⟩⟩,
      t.shield_restoration q.space q.input_shield hx⟩,?_⟩
  refine disjoint_left.mpr fun y hy ha => ?_
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (t.shield_restoration q.space (q.magnetic_shield hj) hx) hy ha

theorem withheld (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J))
    (h : Trial.Substitute.Comparison (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P))
      (Trial.Magnetic.labels (White.labels (J ∪ q.L) (Trial.Substitute.remain Y₀ Y q.cut)) q.A) (Trial.Magnetic.old (truth q.F))
      (Trial.Magnetic.fresh {q.trial}) (Trial.Magnetic.old (truth q.Z)) (t.continuation q.i) (B/N^9)) :
    q.Withheld (t.W g J) μ X V J P Y₀ Y B :=
  ⟨h,q.generate ..,q.sources_inside hw hv,fun _ hx => t.reopen_cover g hw q.active q.selected hx,
    q.sources_clear hw hp,union_subset_union (Subset.refl _) (q.inside_L hw),
    q.inside_F hw,q.inside_A hw,t.withdraw_inside g hw q.active q.selected⟩

end Visit

end

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid β ν R N}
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
    (hp : Disjoint P (t.W g J)) : Trial.Substitute.Screen V P q.Z q.A where
  V := q.T
  cover := (q.domain hw hv).trans sdiff_subset
  wall := (q.inside_Z hw).trans (subset_union_right.trans (subset_union_left.trans hv))
  boundary := inset_boundary _ _
  outside := hp.mono_right (q.inside_T hw)
  split _ hj := q.outer_split hj ((q.inside_A hw _ hj).trans
    (subset_union_right.trans (subset_union_left.trans hv)))

def innerScreen (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J)) : Trial.Substitute.Screen V P q.Q q.A where
  V := t.chamber q.o q.i
  cover := (t.chamber_inset q.active q.selected).trans ((q.domain hw hv).trans sdiff_subset)
  wall := (q.clear_Q hw hv hp).trans sdiff_subset
  boundary := halo_boundary _ _
  outside := hp.mono_right ((t.chamber_inset q.active q.selected).trans (q.inside_T hw))
  split _ hj := q.inner_split hj ((q.inside_A hw _ hj).trans
    (subset_union_right.trans (subset_union_left.trans hv)))

theorem reads_old (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hp : Disjoint P (t.W g J)) :
    Trial.Magnetic.Inside (q.innerScreen hw hv hp).V (Trial.Magnetic.old (truth q.F)) :=
  Trial.Magnetic.inside_truth.mpr (t.wall_chamber q.o q.i)

end Visit

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
