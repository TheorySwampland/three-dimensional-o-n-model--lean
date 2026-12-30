module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Unitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Result
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! The patch of all sites sampled in an open region implements every
unitary of its local algebra on finitely many vectors. When the region lies
beyond a coordinate plane, a containing rectangle may be taken on the same side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Equator.Loop.Time.Light.Recover
open Metric
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "N" => localNet hν (nested_le U hW) ht
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) ht ((a:ℂ)*Complex.I))

variable {D : Set ℂ}

open scoped Classical
/-- The full patch sampled in the region. -/
def portion (t : ℕ → ℝ) (D : Set ℂ) : Patch :=
  fun i n => (Equator.Plane.layer n).filter fun x => samplePoint t i x ∈ D

theorem portion_fit (t : ℕ → ℝ) (D : Set ℂ) (p : Index) :
    (portion t D).bits p ⊆ Patch.total p :=
  Equator.Plane.block_mono le_rfl (Finset.filter_subset _ _)

theorem portion_localized (hD : IsOpen D) :
    Localized (nested U W) (realize hν (nested_le U hW) ht) (portion t D) (N D) := by
  refine localized hν (nested_le U hW) ht (.of_forall (portion_fit t D)) ?_
  rintro Q X Y ⟨a,b,hab,hQ⟩ hX hY
  obtain ⟨δ,hδ,hδ'⟩ := (compact_rectangle a b).exists_cthickening_subset_open hD hab
  refine Equator.Loop.Time.Lower.Surface.ExteriorTest.commute
    (Equator.Loop.Time.Lower.Duality.exterior_actual hν hW ht) hδ hQ ?_ hX hY
  refine .of_forall fun p y hy z hz => ?_
  by_contra! hy'
  have hyD := hδ' (mem_cthickening_of_dist_le _ z δ _ hz hy'.le)
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,hyD⟩)

/-- A contraction on the full patch realizes the required matrix elements. -/
theorem unitary_observe (hD : IsOpen D) {A : H →L[ℂ] H} (hA : A ∈ N D)
    (hu : A ∈ unitary (H →L[ℂ] H)) (s : Finset H) :
    ∃ X : operators Wave.Layer, Wave.On (nested U W) (portion t D) X ∧ (∀ p, ‖X.val p‖ ≤ 1) ∧
      ∀ x ∈ s, observe hν (nested_le U hW) ht X x = A x := by
  obtain ⟨X,hX,hb,he⟩ := unitary_lift (nested_le U hW) (.of_forall (portion_fit t D))
    (portion_localized hν hW ht hD) hA hu s
  exact ⟨X,hX,hb,by rwa [realize_observe] at he⟩

/-- The full patch of a disk lies in a compact rectangle of a larger disk. -/
theorem portion_ball (V : Ultrafilter Index) (t : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    InRect V t (ball 0 (4*r)) (portion t (ball 0 r)) := by
  refine ⟨⟨-r,-r⟩,⟨r,r⟩,fun z hz => ?_,.of_forall fun i x hx => ?_⟩
  · obtain ⟨⟨ha,hb⟩,hc,hd⟩ := mem_rectangle.mp hz
    have h₁ : |z.re| ≤ r := abs_le.mpr ⟨ha,hc⟩
    have h₂ : |z.im| ≤ r := abs_le.mpr ⟨hb,hd⟩
    exact mem_ball_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im z).trans_lt
      (by linarith only [h₁,h₂,hr]))
  · have hm : ‖samplePoint t i.1 x‖ < r := mem_ball_zero_iff.mp (Finset.mem_filter.mp hx).2
    have h₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans hm.le)
    have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans hm.le)
    exact mem_rectangle.mpr ⟨⟨h₁.1,h₂.1⟩,h₁.2,h₂.2⟩

/-- A bounded subset of a closed coordinate half plane fits in a coordinate
rectangle in that half plane. -/
theorem rect_beyond {L : ℝ} (h : Bornology.IsBounded D)
    (hd : (∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨
      (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) (V : Ultrafilter Index) (t : ℕ → ℝ) :
    ∃ E j side, Beyond L E j side ∧ InRect V t E (portion t D) := by
  obtain ⟨C,hC⟩ := h.exists_norm_le
  have hr (y : ℂ) (hy : y ∈ D) := abs_le.mp ((Complex.abs_re_le_norm y).trans (hC y hy))
  have hi (y : ℂ) (hy : y ∈ D) := abs_le.mp ((Complex.abs_im_le_norm y).trans (hC y hy))
  have hfit (a b : ℂ) (h : D ⊆ rectangle a b) : InRect V t (rectangle a b) (portion t D) :=
    ⟨a,b,Set.Subset.rfl,.of_forall fun _ _ hx => h (Finset.mem_filter.mp hx).2⟩
  rcases hd with hd | hd | hd | hd
  · refine ⟨_,0,true,?_,hfit ⟨L,-C⟩ ⟨C,C⟩ ?_⟩
    · exact fun _ hy => (mem_rectangle.mp hy).1.1
    · exact fun y hy => mem_rectangle.mpr ⟨⟨hd y hy,(hi y hy).1⟩,(hr y hy).2,(hi y hy).2⟩
  · refine ⟨_,0,false,?_,hfit ⟨-C,-C⟩ ⟨-L,C⟩ ?_⟩
    · exact fun _ hy => (mem_rectangle.mp hy).2.1
    · exact fun y hy => mem_rectangle.mpr ⟨⟨(hr y hy).1,(hi y hy).1⟩,hd y hy,(hi y hy).2⟩
  · refine ⟨_,1,true,?_,hfit ⟨-C,L⟩ ⟨C,C⟩ ?_⟩
    · exact fun _ hy => (mem_rectangle.mp hy).1.2
    · exact fun y hy => mem_rectangle.mpr ⟨⟨(hr y hy).1,hd y hy⟩,(hr y hy).2,(hi y hy).2⟩
  · refine ⟨_,1,false,?_,hfit ⟨-C,-C⟩ ⟨C,-L⟩ ?_⟩
    · exact fun _ hy => (mem_rectangle.mp hy).2.2
    · exact fun y hy => mem_rectangle.mpr ⟨⟨(hr y hy).1,(hi y hy).1⟩,(hr y hy).2,hd y hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
