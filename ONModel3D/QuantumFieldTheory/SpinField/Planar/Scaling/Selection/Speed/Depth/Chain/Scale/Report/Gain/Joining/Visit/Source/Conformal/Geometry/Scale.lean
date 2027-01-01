module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Geometry.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancel the common pole and similarity scales from a translated inverted reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Kelvin

open Critical.Interaction (Kernel Conformal)
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion reflection)
open Stress.Geometry (radius_pos radius_sq radius_mulVec reflection_apply reflection_orthogonal)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius inv_ne)
open Current.SpinOne (inversion_radius inversion_sub)
open Recovery.Letter.Restart.Symmetry (point)
open scoped Classical

variable {n : ℕ} {δ : ℝ} {K : Kernel 2} {x : Config 2 n} {b y : Point 2}
open Finset

variable {c : Fin n → Fin 2}

def price (δ : ℝ) (x : Config 2 n) := ∏ i, ((radius (x i)^2)⁻¹)^δ

theorem price_pos (δ : ℝ) (hx : ∀ i, x i ≠ 0) : 0 < price δ x :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (inv_pos.mpr (pow_pos (radius_pos (hx i)) _)) _

theorem price_shift (δ : ℝ) (hb : b ≠ 0)
    (h₀ : ∀ i, x i ≠ 0) (hh : ∀ i, x i + b ≠ 0) :
    price δ (fun i => inversion (x i + b) - inversion b) *
        (∏ i, radius (x i) ^ (2*δ)) =
      price δ (fun i => inversion (x i + b)) * ((radius b ^ 2)^δ)^n := by
  have he := Finset.prod_congr (rfl : (univ : Finset (Fin n)) = univ)
    (fun i _ => factor δ hb (h₀ i) (hh i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  exact he

theorem cancel {U R L T X Y : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hp : U * R = L * T) (he : U * (T⁻¹ * Y) = L * X) :
    Y = R * X := by
  apply mul_left_cancel₀ hU.ne'
  rw [← mul_assoc U R,hp]
  calc
    U * Y = U * (T⁻¹ * Y) * T := by field_simp
    _ = L * T * X := by rw [he,mul_right_comm]

theorem scaled {s : ℝ} (hs : 0 < s) (δ : ℝ) (n : ℕ) :
    s^(-(n:ℝ)*δ) = ((s^δ)^n)⁻¹ := by
  rw [neg_mul,Real.rpow_neg hs.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hs.le]

theorem translated_pole (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (hh : ∀ i, x i + b ≠ 0) :
    (∀ i, inversion (x i + b) - inversion b ≠ 0) ∧
      (inversion ∘ (fun i => inversion (x i + b) - inversion b)) =
        fun i => radius b ^ 2 • (reflection b).mulVec (inversion (x i)) + -b := by
  have hn (i) : b ≠ x i + b := by
    intro he
    exact hx i (add_right_cancel (he.symm.trans (zero_add b).symm))
  refine ⟨fun i => sub_ne_zero.mpr (inv_injective.ne (hn i).symm),?_⟩
  funext i
  rw [Function.comp_apply,inversion_sub hb (hh i) (hn i),add_sub_cancel_right,sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Kelvin
end
