module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Projection
import Mathlib.Tactic.LinearCombination

/-! # Identification of the regular matrix elements in both orders -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter
open scoped InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]

namespace Ultra

/-- Eventual commutation of bounded sections gives commutation in the completed
Hilbert ultraproduct. -/
theorem operator_commute (V : Ultrafilter ι) {X Y : operators E}
    (h : ∀ᶠ i in V, Commute (X.val i) (Y.val i)) :
    Commute (operator V X) (operator V Y) := by
  show operator V X * operator V Y = operator V Y * operator V X
  apply operator_ext V
  intro x
  change operator V X (operator V Y (vector V x)) = operator V Y (operator V X (vector V x))
  simp only [operator_vector]
  apply vector_eq
  filter_upwards [h] with i hi
  simp only [act_apply]
  exact DFunLike.congr_fun hi.eq _

end Ultra

namespace Frequency

/-- The even and odd filter identities recover both regular matrix elements of
a pair of commuting operators. -/
theorem pair [∀ i, CompleteSpace (E i)] (D : Ultra.Flow E) (V : Ultrafilter ι)
    {X Y : Ultra.operators E} {u v : Ultra.Space V E}
    (hc : Commute (Ultra.operator V X) (Ultra.operator V Y))
    (h : ∀ odd : Bool,
      ⟪u, Ultra.operator V X (part D V odd (Ultra.operator V Y v))⟫_ℂ =
        phase odd * ⟪u, Ultra.operator V Y (part D V odd (Ultra.operator V X v))⟫_ℂ) :
    ⟪u, Ultra.operator V X (Ultra.operator V Y v)⟫_ℂ =
        ⟪u, Ultra.operator V X ((D.regular V).starProjection (Ultra.operator V Y v))⟫_ℂ ∧
      ⟪u, Ultra.operator V X (Ultra.operator V Y v)⟫_ℂ =
        ⟪u, Ultra.operator V Y ((D.regular V).starProjection (Ultra.operator V X v))⟫_ℂ := by
  let full := ⟪u, Ultra.operator V X (Ultra.operator V Y v)⟫_ℂ
  let reverseFull := ⟪u, Ultra.operator V Y (Ultra.operator V X v)⟫_ℂ
  let regular := ⟪u, Ultra.operator V X ((D.regular V).starProjection (Ultra.operator V Y v))⟫_ℂ
  let reverseRegular := ⟪u, Ultra.operator V Y ((D.regular V).starProjection (Ultra.operator V X v))⟫_ℂ
  have hfull : full = reverseFull :=
    congrArg (fun T : Ultra.Space V E →L[ℂ] Ultra.Space V E => ⟪u, T v⟫_ℂ) hc.eq
  have heven : regular = reverseRegular := by
    simpa [regular, reverseRegular, part_false, phase] using h false
  have hodd :
      (mass : ℂ) * (full - regular) = -((mass : ℂ) * (reverseFull - reverseRegular)) := by
    have ho := h true
    simp only [part_true, map_smul, map_sub, inner_smul_right, inner_sub_right] at ho
    simpa [full, regular, reverseFull, reverseRegular, phase] using ho
  have hcancel : full - regular = -(reverseFull - reverseRegular) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr mass_pos.ne') (hodd.trans (mul_neg _ _).symm)
  rw [← hfull, ← heven] at hcancel
  have hzero : full - regular = 0 := by
    linear_combination (1 / 2 : ℂ) * hcancel
  have hregular := sub_eq_zero.mp hzero
  exact ⟨hregular, hregular.trans heven⟩

end Frequency
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
