module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Isometry.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Reflection

/-! The lattice swap and reflection transport the physical planar algebras exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Symmetry.Flip

open Filter MeasureTheory StatisticalMechanics
open Recovery.Plane.Cone
open UniqueCFT.Entropy
open UniqueCFT.Geometry.Wedge
open Light.Plane (nested nested_le Hilbert toWhole observe time origin localNet InRect rectangle)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (f : Flip)
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "H" => Hilbert hν hV ht
local notation "J" => toWhole hν hW ht
local notation "M" => localNet hν hV ht
local notation "τ" => time hν hV ht
local notation "S" => f.shift hν hW ht

theorem shift_symm (x : H) : (S).symm x = S x := by
  apply (S).injective
  rw [LinearIsometryEquiv.apply_symm_apply,shift_twice]

theorem inverse : (S)⁻¹ = S := by
  apply LinearIsometryEquiv.ext
  exact f.shift_symm hν hW ht

theorem observation {D : Set ℂ} {P : Light.Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : InRect (nested U W) t D P) (hX : Light.Wave.On (nested U W) P X) :
    (S).conjStarAlgEquiv (observe hν hV ht X) ∈ M (f.plane '' D) := by
  have hf := hP.framed
  obtain ⟨a,b,hab,hp⟩ := hP
  let B (i : ℕ) := Light.Edge.region t i a b
  have hb : InRect (nested U W) t D (fun i _ => B i) :=
    ⟨a,b,hab,.of_forall fun p z hz => (Light.Edge.mem_region t p.1 a b z).mp hz⟩
  have hr : ∀ᶠ i in U, Light.Plane.rowOn W X i (B i) :=
    Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle a b) hp hX
  apply Physical.mem_pair
  intro x z
  obtain ⟨K,T,hT,he⟩ := Position.select_pair hν hW ht hr (J (S x)) (J (S z))
  have hfix (n : ℕ) :
      Light.Edge.Fixed hν ((B n).map f.site.toEmbedding) K ((f.reading hν T).val n) :=
    f.fixed_digit hν (hT n)
  obtain ⟨Y,hY,hy,_⟩ := Position.digit_lift hν U hW hfix
  have hq := f.inRect hb
  refine ⟨_,Light.Plane.observe_mem hν hV ht hq hY,?_,?_⟩
  · change S (observe hν hV ht X ((S).symm x)) = _
    have hx := f.compare hν hW ht hf hq.framed hX hY hy (S x) (fun s hs => (he s hs).1)
    rw [shift_twice] at hx
    rw [shift_symm]
    exact hx
  · change S (observe hν hV ht X ((S).symm z)) = _
    have hz := f.compare hν hW ht hf hq.framed hX hY hy (S z) (fun s hs => (he s hs).2)
    rw [shift_twice] at hz
    rw [shift_symm]
    exact hz

theorem transfer (D : Set ℂ) : conjugate S (M D) ≤ M (f.plane '' D) := by
  apply conjugate_le.mpr
  apply (Light.Plane.localNet_le hν hV ht).mpr
  intro P X hP hX
  exact mem_conjugate.mpr (f.observation hν hW ht hP hX)

theorem image (D : Set ℂ) : conjugate S (M D) = M (f.plane '' D) := by
  refine le_antisymm (f.transfer hν hW ht D) ?_
  have h := conjugate_le.mp (f.transfer hν hW ht (f.plane '' D))
  have hd : f.plane '' (f.plane '' D) = D := by
    simp only [Set.image_image,f.plane_twice,Set.image_id']
  rwa [hd,f.inverse] at h

theorem time_image {z : ℂ} (hz : 0 ≤ z.im) : (S).conjStarAlgEquiv (τ z) = τ z := by
  apply ContinuousLinearMap.ext
  intro x
  change S (τ z ((S).symm x)) = τ z x
  have he : S (τ z ((S).symm x)) = τ z (S ((S).symm x)) :=
    DFunLike.congr_fun (f.shift_time hν hW ht hz).eq _
  rwa [LinearIsometryEquiv.apply_symm_apply] at he

/-- The real lattice reflection realizes reflection of the physical net. -/
def reflection :
    Surface.Reflection (Physical.translation hν hW ht) M (origin hν hV ht) where
  op := reflect.shift hν hW ht
  fixes := reflect.shift_vacuum hν hW ht
  commute s x := by
    rw [Physical.translation_time]
    exact DFunLike.congr_fun (reflect.shift_time hν hW ht (z := (s : ℂ)) (by simp)).eq x
  image D _ := reflect.image hν hW ht D

end Symmetry.Flip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
