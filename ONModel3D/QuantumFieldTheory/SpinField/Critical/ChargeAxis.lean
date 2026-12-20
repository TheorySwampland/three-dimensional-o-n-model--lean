module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The two circular coordinates and the remaining real coordinates
on a sphere. For any chosen spin, rotate its complex coordinate to
its norm and reflect the remaining coordinates to positive signs.
The transformation is fixed while the integration variable varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (coord continuous_coord)
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {T : Type}

theorem planeRotation_other (h : i ≠ j) (s : ℝ) (v : SpinSpace N)
    {k : Fin N} (hi : k ≠ i) (hj : k ≠ j) : planeRotation h s v k = v k := by
  change planeTurn i j s v k = _
  simp [planeTurn,hi,hj]

theorem coord_rotation (h : i ≠ j) (s : ℝ) (u : Spin N) :
    coord i j (rotateSpin (planeRotation h s) u) =
      Complex.exp (↑(-s) * Complex.I) * coord i j u := by
  change (↑(planeRotation h s u.val i) : ℂ) + Complex.I * ↑(planeRotation h s u.val j) = _
  rw [planeRotation_first,planeRotation_second]
  apply Complex.ext <;>
    simp only [coord,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Real.cos_neg,Real.sin_neg] <;> ring

def transverse (i j : Fin N) (s : Spin N) (k : Fin N) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if k ≠ i ∧ k ≠ j ∧ s.val k < 0 then LinearIsometryEquiv.neg ℝ
  else LinearIsometryEquiv.refl ℝ ℝ

def alignSpin (h : i ≠ j) (s : Spin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  (planeRotation h (coord i j s).arg).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (transverse i j s))

theorem coord_alignSpin (h : i ≠ j) (s u : Spin N) :
    coord i j (rotateSpin (alignSpin h s) u) =
      Complex.exp (↑(-(coord i j s).arg) * Complex.I) * coord i j u := by
  rw [← coord_rotation h]
  let v := planeRotation h (coord i j s).arg u.val
  change (↑(transverse i j s i (v i)) : ℂ) + Complex.I * ↑(transverse i j s j (v j)) =
    ↑(v i) + Complex.I * ↑(v j)
  simp [transverse]

theorem coord_alignSpin_self (h : i ≠ j) (s : Spin N) :
    coord i j (rotateSpin (alignSpin h s) s) = (‖coord i j s‖ : ℂ) := by
  rw [coord_alignSpin,Complex.ofReal_neg,neg_mul,Complex.exp_neg,mul_comm,
    ← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

theorem other_alignSpin (h : i ≠ j) (s u : Spin N) {k : Fin N}
    (hi : k ≠ i) (hj : k ≠ j) :
    (rotateSpin (alignSpin h s) u).val k =
      (if s.val k < 0 then (-1:ℝ) else 1) * u.val k := by
  change transverse i j s k (planeRotation h (coord i j s).arg u.val k) = _
  rw [planeRotation_other h _ _ hi hj]
  by_cases hk : s.val k < 0 <;> simp [transverse,hi,hj,hk]

theorem other_alignSpin_self (h : i ≠ j) (s : Spin N) {k : Fin N}
    (hi : k ≠ i) (hj : k ≠ j) :
    (rotateSpin (alignSpin h s) s).val k = |s.val k| := by
  rw [other_alignSpin h s s hi hj]
  split
  · next hn => rw [neg_one_mul,abs_of_neg hn]
  · next hn => rw [one_mul,abs_of_nonneg (not_lt.mp hn)]

def alignment (h : i ≠ j) (ξ : T → Spin N) : (T → Spin N) ≃ₜ (T → Spin N) :=
  Homeomorph.piCongrRight fun x => rotateSpin (alignSpin h (ξ x))

theorem alignment_preserving [Fintype T] (h : i ≠ j) (ξ : T → Spin N) :
    MeasurePreserving (alignment h ξ) (spinProduct N T) (spinProduct N T) :=
  measurePreserving_pi _ _ (f := fun x => rotateSpin (alignSpin h (ξ x)))
    (fun _ => rotateSpin_measurePreserving _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
