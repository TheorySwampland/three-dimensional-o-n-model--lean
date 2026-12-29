module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At each radius choose the best scalar multiple of the same
magnetic window. To propagate the bound inward one uses the scalar
optimal at the next radius. Its cost in the ordinary norm is
controlled by the leading power bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical
open Stress.Multiple.Expansion.Window (width)
open Stress (ConformalLaw)
open Row (pair)

variable {X Y : Row} {s : Spacing} {μ : FieldLaw 2} {Δ p q A B r c : ℝ}

/-- The input constants A and B may depend on the observation,
including arbitrarily high moments. The output is proportional
to its ordinary second moment. -/
structure Powers (μ : FieldLaw 2) (Δ p q c r : ℝ) (X Y : Row) : Prop where
  left : X.inside
  right : Y.inside
  first : X.square μ
  second : Y.square μ
  positive : 0 < c
  radius : r ≤ 1
  reference : ∀ s : Spacing, s.val ≤ r → c*s.val^p ≤ form μ Δ s Y Y
  upper : ∃ A : ℝ, ∀ s : Spacing, s.val ≤ r → form μ Δ s X X ≤ A*s.val^p
  removal : ∃ B : ℝ, ∀ s : Spacing, s.val ≤ r → ∃ a : ℝ,
    form μ Δ s (remainder X Y a) (remainder X Y a) ≤ B*s.val^q

namespace Powers

variable (h : Powers μ Δ p q c r X Y)
include h

theorem reference_pos (hs : s.val ≤ r) : 0 < form μ Δ s Y Y :=
  (mul_pos h.positive (Real.rpow_pos_of_pos s.property p)).trans_le (h.reference s hs)

variable (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
include hp hc

theorem leading (hs : s.val ≤ r) : form μ Δ s X X ≤ pair μ X X * s.val^p :=
  hp.uniform hc h.left h.first h.radius h.upper.choose_spec s hs

theorem scalar (hs : s.val ≤ r) :
    coefficient μ Δ s X Y ^ 2 ≤ pair μ X X / c := by
  have hy := h.reference_pos hs
  have h₀ := h.positive
  rw [coefficient,div_pow,div_le_div_iff₀ (sq_pos_of_pos hy) h₀]
  calc
    _ ≤ (form μ Δ s X X * form μ Δ s Y Y)*c :=
      mul_le_mul_of_nonneg_right (hp.form_sq hc h.left h.right h.first h.second
        (hs.trans h.radius)) h₀.le
    _ ≤ (pair μ X X * s.val^p * form μ Δ s Y Y)*c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.leading hp hc hs)
        hy.le) h₀.le
    _ = pair μ X X * form μ Δ s Y Y * (c*s.val^p) := by ring
    _ ≤ _ := by
      rw [sq (form μ Δ s Y Y),← mul_assoc (pair μ X X) (form μ Δ s Y Y) (form μ Δ s Y Y)]
      exact mul_le_mul_of_nonneg_left (h.reference s hs)
        (mul_nonneg (Row.pair_nonneg ..) hy.le)

theorem projection_norm (hs : s.val ≤ r) :
    pair μ (projected μ Δ s X Y) (projected μ Δ s X Y) ≤
      2*(1+pair μ Y Y / c)*pair μ X X := by
  refine (remainder_bound h.first h.second _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (h.scalar hp hc hs) (Row.pair_nonneg ..))) zero_le_two).trans_eq ?_
  ring

theorem log_convex (hs : s.val ≤ r) :
    residual μ Δ s X Y ^ 2 ≤
      2*(1+pair μ Y Y / c)*pair μ X X * residual μ Δ (width s s) X Y := by
  have hs' := hs.trans h.radius
  have h₂ : (width s s).val ≤ r := (mul_le_of_le_one_left s.property.le hs').trans hs
  let a := coefficient μ Δ (width s s) X Y
  let P := remainder X Y a
  have hi : P.inside := h.left.join h.right 1 (-a)
  have hu : P.square μ := h.first.join h.second 1 (-a)
  have hz : 0 ≤ residual μ Δ s X Y := hp.form_nonneg hc
    (h.left.join h.right _ _) (h.first.join h.second _ _) hs'
  have ho := optimal hc h.left.good h.right.good h.first h.second (h.reference_pos hs) a
  refine (pow_le_pow_left₀ hz ho 2).trans ((hp.log_convex hc hi hu hs').trans ?_)
  exact mul_le_mul_of_nonneg_right (h.projection_norm hp hc h₂)
    (hp.form_nonneg hc hi hu (h₂.trans h.radius))

theorem bound (hs : s.val ≤ r) :
    residual μ Δ s X Y ≤ 2*(1+pair μ Y Y / c)*pair μ X X * s.val^q := by
  obtain ⟨B,hB⟩ := h.removal
  have hh := Row.pair_nonneg μ X
  have hh' := Row.pair_nonneg μ Y
  have hc' := h.positive
  refine amplify (f := fun t => residual μ Δ t X Y) (B := B)
    (by positivity) h.radius ?_ (fun _ ht => h.log_convex hp hc ht) s hs
  intro t ht
  obtain ⟨a,ha⟩ := hB t ht
  exact (optimal hc h.left.good h.right.good h.first h.second (h.reference_pos ht) a).trans ha

end Powers
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
