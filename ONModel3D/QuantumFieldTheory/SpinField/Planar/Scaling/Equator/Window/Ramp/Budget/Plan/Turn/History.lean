module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Label

/-! The true, magnetic and retained Gaussian history before a visit.
Only the exterior part of the initial panel is kept as the base
record of the conditional event estimate. -/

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

variable {D : Finset White.Tag}

theorem prior_sites (hw : 1/g.width ≤ N^t.β) :
    (J ∪ q.L) ∪ q.Z ⊆ J ∪ t.W g J :=
  union_subset (union_subset_union (Subset.refl _) (q.inside_L hw))
    ((q.inside_Z hw).trans subset_union_right)

theorem prior_magnetic (hw : 1/g.width ≤ N^t.β) : ∀ j ∈ q.A, j.2.1 ⊆ J ∪ t.W g J :=
  fun j hj => (q.inside_A hw j hj).trans subset_union_right

theorem frame (hμ : InRegion betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hd : ∀ j ∈ D, j.1 ∈ V) :
    Frame μ V P (J ∪ q.L) q.Z D q.A := by
  have hs := (q.prior_sites hw).trans (subset_union_left.trans hv)
  have hm := subset_union_right.trans hs
  have hj := subset_union_left.trans hs
  have hp' := subset_union_right.trans hv
  have hz := (hμ V (Subset.refl _)).window
  have ha : ∀ j ∈ q.A, j.2.1 ⊆ V :=
    fun j h => (q.prior_magnetic hw j h).trans (subset_union_left.trans hv)
  exact ⟨hμ,hp',⟨hz,hj,subset_sdiff.mpr ⟨hm,q.clear_Z hw⟩,hd,ha⟩,
    ⟨hz,union_subset hj hp',subset_sdiff.mpr ⟨hm,disjoint_union_right.mpr
      ⟨q.clear_Z hw,hp.symm.mono_left (q.inside_Z hw)⟩⟩,hd,ha⟩⟩

theorem setting (hμ : InRegion betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J)) (hp' : Disjoint P J)
    (hy : Y.support ⊆ t.W g J) :
    Setting μ V J P (t.W g J) (J ∪ q.L) q.Z
      (remain ⟨∅,fun _ => 0⟩ Y q.cut) q.A := by
  refine ⟨hμ,hv,subset_union_left,q.prior_sites hw,q.clear_Z hw,
    disjoint_union_right.mpr ⟨hp',hp⟩,?_,q.prior_magnetic hw⟩
  intro j hj
  rcases mem_union.mp (mem_filter.mp hj).1 with h|h
  · simp [Bridge.tags] at h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_union_right _ (hy hx)

theorem kept_tags (hw : 1/g.width ≤ N^t.β) (Y₀ Y : Panel) :
    Bridge.tags (mask Y₀ (t.W g J)) ⊆ remain Y₀ Y q.cut := by
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem
    (fun x => (x,Y₀.weight x)) ha),fun h => hb (t.withdraw_inside g hw q.active q.selected h)⟩


theorem background (hμ : InRegion betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy : Y.support ⊆ t.W g J)
    (hd : ∀ j ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, j.1 ∈ V) :
    Background μ V J P (t.W g J) (J ∪ q.L) q.Z (remain Y₀ Y q.cut) q.A
      (mask Y₀ (t.W g J)) := by
  refine ⟨q.frame hμ hw hv hp (fun j hj => hd j (mem_filter.mp hj).1),
    subset_union_left.trans hv,subset_union_left,q.prior_sites hw,hp,q.kept_tags hw Y₀ Y,
    ?_,q.prior_magnetic hw⟩
  intro j hj
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
  exact mem_union_right _ ((masked_tags Y₀ hy).2 j
    (mem_sdiff.mpr ⟨(mem_filter.mp ha).1,hb⟩))

theorem mask_disjoint (h : Disjoint Y₀.support (t.W g J)) :
    mask Y₀ (t.W g J) = Y₀ := by
  unfold mask
  rw [sdiff_eq_self_of_disjoint h]

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
