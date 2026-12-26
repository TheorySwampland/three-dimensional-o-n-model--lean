module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Fourier
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Translation
import Mathlib.Tactic

/-! The spatial phase agrees with the positive-sine convention of the transverse translation characters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open FixedCenter.Large.Spectrum (character wind)

theorem volume_pos (L : ℕ+) {r : ℕ} (hr : 0 < r) : 0 < volume L r := by
  have := L.pos
  unfold volume
  positivity

theorem residue_zero (L : ℕ+) (r : ℕ) : residue L r 0 = 0 := by
  simp [residue]

theorem residue_add (L : ℕ+) (r : ℕ) (k l : Frequency) :
    residue L r (k+l) = residue L r k + residue L r l := by
  simp [residue]

theorem residue_neg (L : ℕ+) (r : ℕ) (k : Frequency) :
    residue L r (-k) = -residue L r k := by
  simp [residue]

variable [NeZero r]

theorem phase_apply (L : ℕ+) (r : ℕ) [NeZero r] (k : Frequency)
    (j : ZMod (r * L.val)) (x : Square L) :
    phase L r k (j, x 0, x 1) =
      ZMod.stdAddChar ((k.1 : ZMod (r * L.val)) * j) * Fock.translation x k.2 := by
  simp only [phase, character, residue, wind, Fock.translation, Copy.phase_apply, Copy.reduce,
    Fin.sum_univ_two, AddChar.map_add_eq_mul]

theorem phase_add (k : Frequency) (x y : Box L r) :
    phase L r k (x+y) = phase L r k x * phase L r k y :=
  FixedCenter.Large.Spectrum.character_add _ _ _

theorem phase_neg (k : Frequency) (x : Box L r) : phase L r (-k) x = conj (phase L r k x) := by
  rw [phase, residue_neg, FixedCenter.Large.Spectrum.character_comm,
    FixedCenter.Large.Spectrum.character_neg, FixedCenter.Large.Spectrum.character_comm, phase]

theorem phase_zero (x : Box L r) : phase L r 0 x = 1 := by
  rw [phase, residue_zero, FixedCenter.Large.Spectrum.character_comm,
    FixedCenter.Large.Spectrum.character_zero]

theorem phase_norm (k : Frequency) (x : Box L r) : ‖phase L r k x‖ = 1 := by
  simp [phase, character, wind, ZMod.stdAddChar_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
