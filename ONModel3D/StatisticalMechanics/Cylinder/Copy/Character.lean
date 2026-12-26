module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Label
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-! Translation characters and finite Fourier orthogonality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open scoped ComplexConjugate

variable {L : ℕ+}

def phase (k : Square L) : AddChar (Square L) ℂ where
  toFun y := ZMod.stdAddChar (∑ i, k i * y i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' y z := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

theorem phase_apply (k y : Square L) :
    phase k y = ZMod.stdAddChar (∑ i, k i * y i) := rfl

theorem phase_symm (k y : Square L) : phase k y = phase y k := by
  simp [phase_apply,mul_comm]

theorem phase_neg (k y : Square L) : phase k (-y) = phase (-k) y := by
  simp [phase_apply]

theorem phase_norm (k y : Square L) : ‖phase k y‖ = 1 := by
  simp [phase_apply,ZMod.stdAddChar_apply]

theorem phase_conj (k y : Square L) : conj (phase k y) = phase k (-y) := by
  rw [AddChar.map_neg_eq_inv]
  simp [phase_apply,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj]

theorem phase_single (k : Square L) (i : Fin 2) :
    phase k (Pi.single i 1) = ZMod.stdAddChar (k i) := by
  rw [phase_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem phase_reduce (L : ℕ+) (k : Momentum) (i : Fin 2) :
    phase (reduce L k) (Pi.single i 1) =
      Complex.exp (Complex.I * (2 * Real.pi * (k i : ℝ) / L.val : ℝ)) := by
  rw [phase_single,reduce,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem phase_eq_zero (k : Square L) : phase k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    apply ZMod.injective_stdAddChar
    rw [← phase_single,h]
    simp
  rintro rfl
  ext y
  simp [phase_apply]

theorem sum_phase (k : Square L) :
    ∑ y, phase k y = if k = 0 then (Fintype.card (Square L) : ℂ) else 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  simp only [phase_eq_zero]

theorem sum_phase_left (y : Square L) :
    ∑ k, phase k y = if y = 0 then (Fintype.card (Square L) : ℂ) else 0 := by
  simpa only [phase_symm y] using sum_phase y

theorem sum_phase_mul (k j : Square L) :
    ∑ y, phase k (-y) * phase j y =
      if k = j then (Fintype.card (Square L) : ℂ) else 0 := by
  have h (y : Square L) : phase k (-y) * phase j y = phase (-k+j) y := by
    rw [phase_neg,phase_symm (-k),phase_symm j,phase_symm (-k+j),AddChar.map_add_eq_mul]
  simp only [h,sum_phase,neg_add_eq_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
