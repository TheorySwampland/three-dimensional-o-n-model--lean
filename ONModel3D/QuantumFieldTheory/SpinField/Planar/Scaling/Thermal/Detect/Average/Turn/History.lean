module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Curtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll

/-! The true, magnetic and retained Gaussian history before a visit, in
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

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid β ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

variable {D : Finset White.Tag}

theorem prior_sites (hw : 1/g.width ≤ N^t.β) :
    (J ∪ q.L) ∪ q.Z ⊆ J ∪ t.W g J :=
  union_subset (union_subset_union (Subset.refl _) (q.inside_L hw))
    ((q.inside_Z hw).trans subset_union_right)

theorem prior_magnetic (hw : 1/g.width ≤ N^t.β) : ∀ j ∈ q.A, j.2.1 ⊆ J ∪ t.W g J :=
  fun j hj => (q.inside_A hw j hj).trans subset_union_right

theorem frame (hμ : LayerBridge.Surface.InRegion β V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hd : ∀ j ∈ D, j.1 ∈ V) :
    Trial.Substitute.Frame β μ V P (J ∪ q.L) q.Z D q.A := by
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

theorem kept_tags (hw : 1/g.width ≤ N^t.β) (Y₀ Y : Panel) :
    Bridge.tags (mask Y₀ (t.W g J)) ⊆ Trial.Substitute.remain Y₀ Y q.cut := by
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem
    (fun x => (x,Y₀.weight x)) ha),fun h => hb (t.withdraw_inside g hw q.active q.selected h)⟩

theorem background (hμ : LayerBridge.Surface.InRegion β V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy : Y.support ⊆ t.W g J)
    (hd : ∀ j ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, j.1 ∈ V) :
    Trial.Substitute.Background β μ V J P (t.W g J) (J ∪ q.L) q.Z (Trial.Substitute.remain Y₀ Y q.cut) q.A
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

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics

variable {μ : State} {X : ℝ} {V W P Q : Finset Site} {D : Finset Label}
    {B : Finset Trial.Magnetic.Entry}

theorem curtain (hμ : ResamplesWindow β V μ) (hp : Disjoint P W)
    (hb : Trial.Magnetic.Inside W B) (hq : Q ⊆ W) :
    cmi (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old D ∪ B) (Trial.Magnetic.old (truth Q)) ≤
      cmi (Shell.H μ X V) (truth P) D (truth W) := by
  have hd : Disjoint (Trial.Magnetic.old (truth P)) B := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj'
    exact disjoint_left.mp hp hx (hb _ hj (mem_singleton_self _))
  rw [← Trial.Magnetic.local_cmi_old]
  apply process (Trial.Magnetic.submodular hμ X) (Trial.Magnetic.old_disjoint
    (truth_disjoint hp)) hd
  apply Trial.Magnetic.private_channels hμ
  intro i hi x hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (mem_union_right _
    (Trial.Magnetic.mem_old.mpr ((mem_truth _ _).mpr
      (hb.union (Trial.Magnetic.inside_truth.mpr hq) i hi hx)))))

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

section

variable {β : ℝ}

open Filter MeasureTheory Finset StatisticalMechanics Scale
open scoped Real

variable {α : ℝ} {J : ℕ}

def Reserve.shell (a : Reserve α J) (C U κ : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) {R i : ℕ} {c : Site} {J₀ P S Λ V : Finset Site}
    (t : Grid β ν R N) (G : Gap c R S) (σ : SpinConfiguration 2)
    (X Z : ℝ) (Y₀ Y : Panel),
    let μ := volumeLaw β Λ 0 σ
    let W := t.W G J₀
    (R:ℝ) * Thermal.m β ≤ 1 → t.Matches a C i → 1/G.width ≤ N^t.β → N^4 ≤ R →
    LayerBridge.Surface.InRegion β V μ → V ⊆ Λ → J₀ ∪ W ∪ P ⊆ V → Disjoint P W →
    Disjoint Y₀.support W → Y₀.Fits V Z → Y.Fits W Z →
    0 < X → X ≤ NonGaussian.boxSum ν R → 0 ≤ Z → Z/X ≤ U * (precision t.α ν R t.r / NonGaussian.boxSum ν R) →
    (∀ e : Set White.Sample,
      (∫ q in e, max (Centered.increment β μ X V J₀ P W Y₀ q) 0 ∂White.law μ X) ≤
        N^10 * √((White.law μ X).real e)) →
      t.Replaced (t.U G J₀) μ X V P (truth J₀ ∪ Y₀.read) Y W κ

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
end
