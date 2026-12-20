module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DoubleFlip
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.TransverseMean
import Mathlib.Tactic.Linarith

/-! Odd parts under a transverse coordinate reflection in
longitudinal-zero/short.md, lines 22 and 58–79. Reflection fixes the field
axis and preserves the null space of the wave on readings of degree at most four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField
open Critical.AxialComparison (bySign)

variable {N : ℕ+} {x y : Fin N} {F G : Spin N → ℝ}

def axisFlip (y : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  doubleFlipIsometry y y false true

theorem axisFlip_self (y : Fin N) (s : SpinSpace N) : axisFlip y s y = -s y := by
  change bySign (if y = y then true else true)
    (bySign (if y = y then false else true) (s y)) = _
  simp [bySign]

theorem axisFlip_other (hxy : x ≠ y) (s : SpinSpace N) : axisFlip y s x = s x := by
  change bySign (if x = y then true else true)
    (bySign (if x = y then false else true) (s x)) = _
  simp [hxy, bySign]

theorem axisValue_flip_self (y : Fin N) (s : Spin N) :
    axisValue y (rotateSpin (axisFlip y) s) = -axisValue y s :=
  axisFlip_self y s.val

theorem axisValue_flip_other (hxy : x ≠ y) (s : Spin N) :
    axisValue x (rotateSpin (axisFlip y) s) = axisValue x s :=
  axisFlip_other hxy s.val

def oddPart (y : Fin N) : (Spin N → ℝ) →ₗ[ℝ] (Spin N → ℝ) :=
  (1/2 : ℝ) • (LinearMap.id - LinearMap.funLeft ℝ ℝ (rotateSpin (axisFlip y)))

theorem oddPart_eq (y : Fin N) (F : Spin N → ℝ) :
    oddPart y F = (1/2 : ℝ) • (F - F ∘ rotateSpin (axisFlip y)) := rfl

theorem oddPart_apply (y : Fin N) (F : Spin N → ℝ) (s : Spin N) :
    oddPart y F s = (1/2 : ℝ) * (F s - F (rotateSpin (axisFlip y) s)) := rfl

theorem DegreeLE.odd {k : ℕ} (hF : DegreeLE k F) (y : Fin N) : DegreeLE k (oddPart y F) :=
  (hF.sub (hF.rotate (axisFlip y))).smul (1/2)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem HasWave.odd_zero (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hF : DegreeLE 4 F) (hz : W F = 0) :
    W (oddPart y F) = 0 := by
  have hr := hw.zero_rotate hν hN hβ (axisFlip y) (axisFlip_other hxy) hF hz
  rw [oddPart_eq, map_smul, map_sub, hz, hr, sub_self, smul_zero]

theorem HasWave.odd_eq (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hF : DegreeLE 4 F) (hG : DegreeLE 4 G)
    (he : W F = W G) : W (oddPart y F) = W (oddPart y G) := by
  have hz : W (F - G) = 0 := by rw [map_sub, he, sub_self]
  have ho := hw.odd_zero hν hN hβ hxy (F := F - G) (hF.sub hG) hz
  rwa [map_sub, map_sub, sub_eq_zero] at ho

theorem axisMean_zero_of_odd (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hxy : x ≠ y) (ho : ∀ s, F (rotateSpin (axisFlip y) s) = -F s) :
    axisMean ν F = 0 := by
  have he := axisMean_rotate hν hN hβ (axisFlip y) (axisFlip_other hxy) F
  simp only [axisMean, Function.comp_apply, ho, integral_neg] at he
  unfold axisMean
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
