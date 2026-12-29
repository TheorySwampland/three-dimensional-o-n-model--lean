module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Commutant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.On

/-! Time-zero commutation with unrestricted joint exterior readings after the heat comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (Hilbert origin localNet realize observe Tested InRect rectangle samplePoint)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν)
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

/-- A rectangle of bounded support and an arbitrary joint exterior reading at
a positive distance have vanishing high-energy cross terms after a positive heat step. -/
def ExteriorTest : Prop :=
  ∀ {a b : ℂ} {δ : ℝ}, 0 < δ → ∀ {Q P : Patch},
    (∀ᶠ p : Index in V, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b) →
    (∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z) →
    ∀ X Y, Light.Wave.On V Q X → Light.Wave.On V P Y →
      ∃ s : ℝ, 0 < s ∧ Tested hν hV ht s X Y

variable {hν hV ht} {a b : ℂ} {δ : ℝ} {Q P : Patch}

theorem ExteriorTest.commute (h : ExteriorTest hν hV ht) (hδ : 0 < δ)
    (hQ : ∀ᶠ p : Index in V, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b)
    (hP : ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z)
    {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hX : Light.Wave.On V Q X) (hY : Light.Wave.On V P Y) :
    Commute (observe hν hV ht X) (observe hν hV ht Y) := by
  obtain ⟨s,hs,hXY⟩ := h hδ hQ hP X Y hX hY
  have hR : InRect V t (rectangle a b) Q := ⟨a,b,Subset.rfl,hQ⟩
  apply Light.Plane.tested_commute hν hV ht hs (hX.commute hY ?_) hXY hR.framed hX
  filter_upwards [hQ,hP] with p hq hp
  apply Plane.block_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (hδ.trans_le (hp x hy _ (hq x hx))).ne (dist_self _).symm

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
