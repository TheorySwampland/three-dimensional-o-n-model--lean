module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Character
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average.Vector

/-! Additive labels for precisely the characters occurring on the Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Motion)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Alphabet (G : Subgroup (Motion H)) (Γ : Type) [AddCommGroup Γ] where
  tag : Γ → Character G
  add : ∀ i j, tag (i+j) = prod (tag i) (tag j)
  zero : ∀ u, (tag 0).val u = 1
  injective : Function.Injective tag
  hits : ∀ χ : Character G, (∃ x, Has χ x ∧ x ≠ 0) → ∃ i, tag i = χ
  occurs : ∀ i, ∃ x, Has (tag i) x ∧ x ≠ 0

namespace Alphabet

variable {G : Subgroup (Motion H)} {Γ : Type} [AddCommGroup Γ] (A : Alphabet G Γ)

theorem neg (i : Γ) : A.tag (-i) = inv (A.tag i) := by
  refine Subtype.ext (funext fun u => ?_)
  change (A.tag (-i)).val u = conj ((A.tag i).val u)
  have hn : (A.tag i).val u ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [(A.tag i).property.1]; exact one_ne_zero)
  refine mul_right_cancel₀ hn ?_
  rw [character_cancel ((A.tag i).property.1 u)]
  change (prod (A.tag (-i)) (A.tag i)).val u = _
  rw [← A.add,neg_add_cancel,A.zero]

theorem ratio (i j : Γ) :
    Equator.Rigid.Special.Axis.MagneticNet.Charge.ratio (A.tag i) (A.tag j) = A.tag (i-j) := by
  rw [sub_eq_add_neg,A.add,A.neg]
  rfl

theorem invariant (x : H) : Has (A.tag 0) x ↔ ∀ u : G, u.val x = x := by
  simp only [Has,A.zero,one_smul]

theorem unique {i j : Γ} {x : H} (hi : Has (A.tag i) x) (hj : Has (A.tag j) x)
    (hx : x ≠ 0) : i = j :=
  A.injective (Subtype.ext (funext fun u => smul_left_injective ℂ hx ((hi u).symm.trans (hj u))))

theorem orthogonal {i j : Γ} {x y : H} (hi : Has (A.tag i) x) (hj : Has (A.tag j) y)
    (hne : i ≠ j) : ⟪x,y⟫_ℂ = 0 :=
  inner_zero hi hj (A.injective.ne hne)

end Alphabet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
