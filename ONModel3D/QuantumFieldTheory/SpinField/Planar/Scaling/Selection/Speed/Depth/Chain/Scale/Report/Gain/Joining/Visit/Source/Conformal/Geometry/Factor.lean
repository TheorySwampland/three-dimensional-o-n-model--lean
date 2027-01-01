module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Choose a pole on a coordinate axis and compare the two transformed distance factors at every insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical.Interaction (Kernel Conformal)
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion reflection)
open Stress.Geometry (radius_pos radius_sq radius_mulVec reflection_apply reflection_orthogonal)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius inv_ne)
open Current.SpinOne (inversion_radius inversion_sub)
open Recovery.Letter.Restart.Symmetry (point)
open scoped Classical

variable {n : ℕ} {δ : ℝ} {K : Kernel 2} {x : Config 2 n} {b y : Point 2}

def reciprocal (K : Kernel 2) (δ : ℝ) (c : Fin n → Fin 2) (x : Config 2 n) :=
  (∏ i, ((radius (x i)^2)⁻¹)^δ) * K n c (inversion ∘ x)

namespace Kelvin

def mirror : Recovery.Letter.Restart.Symmetry.Space := ⟨1,fun i => decide (i = 0)⟩

theorem reflected_axis {r : ℝ} (hr : r ≠ 0) (y : Point 2) :
    (reflection (Pi.single 0 r)).mulVec y = point mirror y := by
  rw [Current.SpinOne.reflect,radius_sq,single_dotProduct,Pi.single_eq_same,
    single_dotProduct]
  funext i
  fin_cases i
  · change y 0 - (2/(r*r)*(r*y 0)) * (Pi.single 0 r : Point 2) 0 = -y 0
    rw [Pi.single_eq_same]
    field_simp
    ring
  · change y 1 - (2/(r*r)*(r*y 0)) * (Pi.single 0 r : Point 2) 1 = y 1
    simp
  · change y 2 - (2/(r*r)*(r*y 0)) * (Pi.single 0 r : Point 2) 2 = y 2
    simp

theorem pole (x : Config 2 n) :
    ∃ b : Point 2, b ≠ 0 ∧ (∀ i, x i + b ≠ 0) ∧
      ∀ y, (reflection b).mulVec y = point mirror y := by
  obtain ⟨r,hr⟩ := ((Set.finite_range fun i => -x i 0).insert 0).exists_notMem
  have h : r ≠ 0 := fun h => hr (Or.inl h)
  refine ⟨Pi.single 0 r,?_,?_,reflected_axis h⟩
  · intro he
    have h₀ := congrFun he 0
    rw [Pi.single_eq_same,Pi.zero_apply] at h₀
    exact h h₀
  intro i he
  have hh := congrFun he 0
  rw [Pi.add_apply,Pi.single_eq_same,Pi.zero_apply] at hh
  exact hr (Or.inr ⟨i,(eq_neg_of_add_eq_zero_right hh).symm⟩)

theorem factor (δ : ℝ) (hb : b ≠ 0) (hy : y ≠ 0) (hh : y + b ≠ 0) :
    ((radius (inversion (y+b) - inversion b)^2)⁻¹)^δ * radius y ^ (2*δ) =
      ((radius (inversion (y+b))^2)⁻¹)^δ * (radius b ^ 2)^δ := by
  have h₁ := radius_pos hb
  have h₂ := radius_pos hy
  have h₃ := radius_pos hh
  have he : radius y ^ (2*δ) = (radius y ^ 2)^δ := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul h₂.le 2 δ
  rw [he,inversion_radius hh hb,add_sub_cancel_right,inv_radius hh,
    ← Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _),
    ← Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)]
  congr 1
  field_simp

end Kelvin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
