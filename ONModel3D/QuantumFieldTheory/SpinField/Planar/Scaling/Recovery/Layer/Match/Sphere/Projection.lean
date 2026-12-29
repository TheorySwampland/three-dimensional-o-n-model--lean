module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Amplify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonal projection onto one magnetic direction at the
chosen reflecting radius. All formulae use readouts of the actual
field, including the one forming the remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical
open Stress (ConformalLaw)
open Row (pair)

def remainder (X Y : Row) (a : ℝ) := X.join Y 1 (-a)

def coefficient (μ : FieldLaw 2) (Δ : ℝ) (s : Spacing) (X Y : Row) :=
  form μ Δ s X Y / form μ Δ s Y Y

def projected (μ : FieldLaw 2) (Δ : ℝ) (s : Spacing) (X Y : Row) :=
  remainder X Y (coefficient μ Δ s X Y)

def residual (μ : FieldLaw 2) (Δ : ℝ) (s : Spacing) (X Y : Row) :=
  form μ Δ s (projected μ Δ s X Y) (projected μ Δ s X Y)

variable {X Y Z : Row} {s : Spacing} {μ : FieldLaw 2} {Δ : ℝ}

theorem remainder_apply (X Y : Row) (a : ℝ) (ω : Field 2) :
    (remainder X Y a).apply ω = X.apply ω - a * Y.apply ω := by
  rw [remainder,Row.join_apply,one_mul,neg_mul,sub_eq_add_neg]

theorem remainder_bound (hx : X.square μ) (hy : Y.square μ) (a : ℝ) :
    pair μ (remainder X Y a) (remainder X Y a) ≤ 2 * (pair μ X X + a^2 * pair μ Y Y) := by
  have hn := Row.pair_nonneg μ (X.join Y 1 a)
  rw [Row.pair_join_left hx hy (hx.join hy 1 a),Row.pair_join_right hx hy hx,
    Row.pair_join_right hx hy hy] at hn
  rw [remainder,Row.pair_join_left hx hy (hx.join hy 1 (-a)),Row.pair_join_right hx hy hx,
    Row.pair_join_right hx hy hy]
  linarith only [hn]

theorem form_sub (hc : ConformalLaw μ Δ) (hx : X.good) (hy : Y.good)
    (hs : X.square μ) (ht : Y.square μ) (s : Spacing) (a : ℝ) :
    form μ Δ s (remainder X Y a) (remainder X Y a) =
      form μ Δ s X X - 2*a*form μ Δ s X Y + a^2*form μ Δ s Y Y := by
  have h₁ := hs.move hc hx.compact s 0
  have h₂ := ht.move hc hy.compact s 0
  have h₃ := h₁.invert hc (hx.shrink Δ s)
  have h₄ := h₂.invert hc (hy.shrink Δ s)
  let P := X.move Δ s 0
  let Q := Y.move Δ s 0
  change pair μ (P.join Q 1 (-a)) ((P.invert Δ).join (Q.invert Δ) 1 (-a)) =
      pair μ P (P.invert Δ) - 2*a*pair μ P (Q.invert Δ) + a^2*pair μ Q (Q.invert Δ)
  have he : pair μ Q (P.invert Δ) = pair μ P (Q.invert Δ) := form_symm hc hy hx s
  rw [Row.pair_join_left h₁ h₂ (h₃.join h₄ 1 (-a)),Row.pair_join_right h₃ h₄ h₁,
    Row.pair_join_right h₃ h₄ h₂,he]
  ring

theorem optimal (hc : ConformalLaw μ Δ) (hx : X.good) (hy : Y.good)
    (hs : X.square μ) (ht : Y.square μ) (hp : 0 < form μ Δ s Y Y) (a : ℝ) :
    residual μ Δ s X Y ≤ form μ Δ s (remainder X Y a) (remainder X Y a) := by
  unfold residual projected coefficient
  rw [form_sub hc hx hy hs ht,form_sub hc hx hy hs ht]
  refine le_of_sub_nonneg ?_
  refine (mul_nonneg (sq_nonneg (a - form μ Δ s X Y / form μ Δ s Y Y)) hp.le).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
