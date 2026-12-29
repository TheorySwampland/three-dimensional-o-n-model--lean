module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Matrix

/-! Products of bounded readings with support a positive distance
from a patch retain such a support. This makes the exterior
variable available at each step of a finite subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter UniqueCFT.Entropy Loop.Time.Light Metric
open Loop.Time.Light.Plane (samplePoint)
open Loop.Time.Lower.Surface (fixed_test)
open Rows (patch patch_fit)
open MeasureTheory
open Equator.Plane.Bridge (Config)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {A B D : Set ℂ} {P Q : Patch}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

def Away (V : Ultrafilter Index) (t : ℕ → ℝ) (D : Set ℂ)
    (Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) : Prop :=
  ∃ (P : Patch) (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p), Y ∈ region V P hP ∧
    ∃ δ > 0, ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ closure D,
      δ ≤ dist (samplePoint t p.1 y) z

theorem Away.mono (hy : Away V t D Y) (ha : A ⊆ D) : Away V t A Y := by
  obtain ⟨P,hP,hY,d,hd,he⟩ := hy
  exact ⟨P,hP,hY,d,hd,he.mono fun _ h y h' z hz =>
    h y h' z (closure_mono ha hz)⟩

theorem Away.mul (hx : Away V t D X) (hy : Away V t D Y) : Away V t D (X*Y) := by
  obtain ⟨P,hP,hX,d,hd,he⟩ := hx
  obtain ⟨Q,hQ,hY,e,hq,hf⟩ := hy
  let R : Patch := fun i n => P i n ∪ Q i n
  have hu (p : Index) : R.bits p = P.bits p ∪ Q.bits p :=
    Equator.Plane.block_union _ _ _
  have hR : ∀ᶠ p in V, R.bits p ⊆ Patch.total p := by
    filter_upwards [hP,hQ] with p hp hQ'
    rw [hu]
    exact Finset.union_subset hp hQ'
  refine ⟨R,hR,(region V R hR).mul_mem (region_mono ?_ hX) (region_mono ?_ hY),
    min d e,lt_min hd hq,?_⟩
  · exact .of_forall fun p => (hu p).symm ▸ Finset.subset_union_left
  · exact .of_forall fun p => (hu p).symm ▸ Finset.subset_union_right
  filter_upwards [he,hf] with p hp hq' y hy z hz
  rcases Finset.mem_union.mp hy with h | h
  · exact (min_le_left ..).trans (hp _ h _ hz)
  exact (min_le_right ..).trans (hq' _ h _ hz)

theorem Away.commute (hy : Away V t D Y) (hD : Sweep.Window D)
    {h : ∀ᶠ p in V, (patch (sites t alignedPose D)).bits p ⊆ Patch.total p}
    (hx : X ∈ region V (patch (sites t alignedPose D)) h) : Commute X Y := by
  obtain ⟨P,hP,hY,d,hd,he⟩ := hy
  refine region_commute ?_ hx hY
  filter_upwards [he] with p hp
  apply Equator.Plane.block_disjoint
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hm := (fixed_test (t := t) hD p.1 p.2.1 x).mp hx
  exact (hd.trans_le (hp x hy _ (subset_closure hm))).ne (dist_self _).symm

theorem Away.of_support (hD : Sweep.Window D) (hd : Disjoint (closure D) (closure A))
    (hp : ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, samplePoint t p.1 y ∈ A)
    {h : ∀ᶠ p in V, P.bits p ⊆ Patch.total p} (hy : Y ∈ region V P h) :
    Away V t D Y := by
  have hi : closure D ⊆ (closure A)ᶜ := fun _ hz => Set.disjoint_left.mp hd hz
  obtain ⟨d,h₁,h₂⟩ := hD.bounded.isCompact_closure.exists_cthickening_subset_open
    isClosed_closure.isOpen_compl hi
  refine ⟨P,h,hy,d,h₁,?_⟩
  filter_upwards [hp] with p hp' y hy z hz
  exact le_of_not_ge fun h' => (h₂ (mem_cthickening_of_dist_le _ z d _ hz h'))
    (subset_closure (hp' _ hy))

theorem Away.of_sites (hv : (V : Filter Index) ≤ mesh U)
    (hD : Sweep.Window D) (hA : Sweep.Window A) (hd : Disjoint (closure D) (closure A))
    (hy : Y ∈ region V (patch (sites t alignedPose A)) (patch_fit hv _)) :
    Away V t D Y :=
  of_support hD hd (Eventually.of_forall fun p y h =>
    (fixed_test (t := t) hA p.1 p.2.1 y).mp h) hy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {M : VonNeumannAlgebra H}

def Acts (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (M : VonNeumannAlgebra H)
    (t : ℕ → ℝ) (D : Set ℂ) (X : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) : Prop :=
  ∀ Y, Away V t D Y → Local S M Y X

theorem Acts.mono (h : Acts S M t A X) (ha : A ⊆ D) : Acts S M t D X :=
  fun Y hy => h Y (hy.mono ha)

theorem Acts.mul (hx : Acts S M t A X) (hy : Acts S M t B Y)
    (ha : A ⊆ D) (hb : B ⊆ D) (hw : Away V t A Y) :
    Acts S M t D (X*Y) := by
  intro T ht
  have h := hx Y hw
  exact (hy T (ht.mono hb)).prepend h.mem h.product (hx _ (hw.mul (ht.mono ha))).product

theorem reference_star (hv : (V : Filter Index) ≤ mesh U) (ν : ProbabilityMeasure Config)
    {A P : Rows.Sites} (ha : ∀ i, A i ⊆ P i) (k : ℕ → ℕ) :
    IsSelfAdjoint ((Rows.referenceTable ν ha k).read V) :=
  Rows.Table.selfAdjoint _ ((Rows.fit hv P k).mono fun p hp =>
    ⟨(Rows.low_bits hp.1).trans hp.2,referenceAt_star ν (ha p.1) (k p.1)⟩)

theorem reference_norm (V : Ultrafilter Index) (ν : ProbabilityMeasure Config)
    {A P : Rows.Sites} (ha : ∀ i, A i ⊆ P i) (k : ℕ → ℕ) :
    ‖(Rows.referenceTable ν ha k).read V‖ ≤ 1 :=
  Rows.Table.norm_read _ V zero_le_one
    (.of_forall fun p => referenceAt_norm ν (ha p.1) (k p.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
