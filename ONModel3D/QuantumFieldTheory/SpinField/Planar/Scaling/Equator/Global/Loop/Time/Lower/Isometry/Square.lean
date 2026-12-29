module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Stage
import UniqueCFT.Entropy.Contact.Motion

/-! Unit speed along either coordinate yields local commutation outside the square cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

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
local notation "M" => localNet hν hV ht
local notation "τ" => time hν hV ht
local notation "T₀" => Physical.translation hν hW ht

open Symmetry (Flip)
open UniqueCFT.Entropy.PulseWord.Algebra (Apart conjugate_mem)

theorem vertical {a b c d : ℂ} {u : ℝ} (hu : |u| < c.im - b.im) :
    ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
      Commute X (τ (u : ℂ) * Y * τ (-(u : ℂ))) := by
  intro X hX Y hY
  let e := Flip.swap.shift hν hW ht
  have hswap {p q : ℂ} {Z} (hZ : Z ∈ M (rectangle p q)) :
      e.conjStarAlgEquiv Z ∈ M (rectangle (Flip.swap.plane p) (Flip.swap.plane q)) := by
    rw [← Flip.swap_rectangle,← Flip.swap.image hν hW ht]
    exact conjugate_mem e hZ
  have he := horizontal hν hW ht (a := Flip.swap.plane a) (b := Flip.swap.plane b)
    (c := Flip.swap.plane c) (d := Flip.swap.plane d) hu _ (hswap hX) _ (hswap hY)
  apply e.conjStarAlgEquiv.injective
  simp only [map_mul]
  have hp : e.conjStarAlgEquiv.toRingEquiv (τ u) = τ u :=
    Flip.swap.time_image hν hW ht (by simp)
  have hn : e.conjStarAlgEquiv.toRingEquiv (τ (-(u : ℂ))) = τ (-(u : ℂ)) :=
    Flip.swap.time_image hν hW ht (by simp)
  rw [hp,hn]
  exact he.eq

/-- Physical locality at any pair of points separated along at least one axis. -/
theorem square (s r : ℝ) (x y : ℂ) (h : |s-r| < |x.re-y.re| ∨ |s-r| < |x.im-y.im|) :
    ∃ D E : Set ℂ, IsOpen D ∧ x ∈ D ∧ IsOpen E ∧ y ∈ E ∧
      Apart (stage T₀ M s D) (stage T₀ M r E) := by
  refine square_speed (T := T₀) (Light.Plane.localNet_mono hν hV ht) ?_ s r x y h
  intro s r a b c d hu
  rw [Physical.translation_time,Physical.translation_time,← neg_sub r s,Complex.ofReal_neg]
  rcases hu with hx | hy
  · exact horizontal hν hW ht hx
  · exact vertical hν hW ht hy

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
