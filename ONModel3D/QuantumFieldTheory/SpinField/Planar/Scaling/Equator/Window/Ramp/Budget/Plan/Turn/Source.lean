module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withheld

/-! A common true support for all non-Gaussian records in a visit.
The only fact about the target sites used here is separation from
the private sampling region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

namespace Visit

open Finset StatisticalMechanics Scale Budget.Geometry
open Trial.Magnetic (Tag old labels fresh localH)
open Trial.Substitute (Comparison Generated remain)

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}

theorem generate {U : Finset Site} (q : t.Visit U) (J P : Finset Site) (D : Finset White.Tag) :
    Generated (q.sources J P) D
      (old (truth P) ∪ (labels (White.labels (J ∪ q.L) D) q.A ∪ old (truth q.F))) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp [labels,fresh,White.labels,truth] at hx
    simp only [sources,mem_union]
    tauto
  · intro j hj
    simpa [labels,fresh,White.labels,truth] using hj
  intro j hj
  have ha : j ∈ q.A := by simpa [labels,old] using hj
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
    (h : Comparison (localH μ X V) (old (truth P))
      (labels (White.labels (J ∪ q.L) (remain Y₀ Y q.cut)) q.A) (old (truth q.F))
      (fresh {q.trial}) (old (truth q.Z)) (t.continuation q.i) (B/N^9)) :
    q.Withheld (t.W g J) μ X V J P Y₀ Y B :=
  ⟨h,q.generate ..,q.sources_inside hw hv,fun _ hx => t.reopen_cover g hw q.active q.selected hx,
    q.sources_clear hw hp,union_subset_union (Subset.refl _) (q.inside_L hw),
    q.inside_F hw,q.inside_A hw,t.withdraw_inside g hw q.active q.selected⟩

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
