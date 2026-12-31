module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical

/-! The internal sign symmetry preserves every physical planar algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Loop.Time

open Filter MeasureTheory StatisticalMechanics
open Recovery.Plane.Cone
open UniqueCFT.Entropy
open UniqueCFT.Geometry.Wedge
open Light.Plane (nested nested_le Hilbert toWhole observe time origin localNet InRect rectangle)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "H" => Hilbert hν hV ht
local notation "J" => toWhole hν hW ht
local notation "M" => localNet hν hV ht
local notation "τ" => time hν hV ht
local notation "S" => shift hν hW ht

theorem shift_symm (x : H) : (S).symm x = S x := by
  apply (S).injective
  rw [LinearIsometryEquiv.apply_symm_apply,shift_twice]

theorem inverse : (S)⁻¹ = S := by
  apply LinearIsometryEquiv.ext
  exact shift_symm hν hW ht

theorem observation {D : Set ℂ} {P : Light.Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : InRect (nested U W) t D P) (hX : Light.Wave.On (nested U W) P X) :
    (S).conjStarAlgEquiv (observe hν hV ht X) ∈ M D := by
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
      Light.Edge.Fixed hν (B n) K ((reading hν T).val n) :=
    fixed_digit hν (hT n)
  obtain ⟨Y,hY,hy,_⟩ := Position.digit_lift hν U hW hfix
  have hq := hb
  refine ⟨_,Light.Plane.observe_mem hν hV ht hq hY,?_,?_⟩
  · change S (observe hν hV ht X ((S).symm x)) = _
    have hx := compare hν hW ht hf hq.framed hX hY hy (S x) (fun s hs => (he s hs).1)
    rw [shift_twice] at hx
    rw [shift_symm]
    exact hx
  · change S (observe hν hV ht X ((S).symm z)) = _
    have hz := compare hν hW ht hf hq.framed hX hY hy (S z) (fun s hs => (he s hs).2)
    rw [shift_twice] at hz
    rw [shift_symm]
    exact hz

theorem transfer (D : Set ℂ) : conjugate S (M D) ≤ M D := by
  apply conjugate_le.mpr
  apply (Light.Plane.localNet_le hν hV ht).mpr
  intro P X hP hX
  exact mem_conjugate.mpr (observation hν hW ht hP hX)

theorem image (D : Set ℂ) : conjugate S (M D) = M D := by
  refine le_antisymm (transfer hν hW ht D) ?_
  have h := conjugate_le.mp (transfer hν hW ht D)
  rwa [inverse] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
end
