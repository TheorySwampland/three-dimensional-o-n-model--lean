module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Law
import Mathlib.Tactic.Linarith

/-! Simultaneous transformations of two observations. The
ordinary pairing is invariant and its absolutely integrable
representative may be used for polarization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row

open MeasureTheory Critical QFTInfra.Foundation
open Stress (ConformalLaw)

def product (X Y : Row) : Row where
  index := X.index ⊕ Y.index
  color := Sum.elim X.color Y.color
  test := Sum.elim X.test Y.test
  rule z := X.rule (fun i => z (.inl i)) * Y.rule (fun i => z (.inr i))
  continuous :=
    (X.continuous.comp (continuous_pi fun _ => _root_.continuous_apply _)).mul
      (Y.continuous.comp (continuous_pi fun _ => _root_.continuous_apply _))

def pair (μ : FieldLaw 2) (X Y : Row) := ∫ ω, X.apply ω * Y.apply ω ∂μ.toMeasure

variable {μ : FieldLaw 2} {X Y Z : Row} {Δ : ℝ}

theorem pair_symm (μ : FieldLaw 2) (X Y : Row) : pair μ X Y = pair μ Y X := by
  simp only [pair,mul_comm (X.apply _)]

theorem pair_self (μ : FieldLaw 2) (X : Row) :
    pair μ X X = ∫ ω, X.apply ω ^ 2 ∂μ.toMeasure := by simp only [pair,sq]

theorem pair_nonneg (μ : FieldLaw 2) (X : Row) : 0 ≤ pair μ X X := by
  rw [pair_self]
  exact integral_nonneg fun _ => sq_nonneg _

theorem pair_move (hc : ConformalLaw μ Δ) (hx : X.compact) (hy : Y.compact)
    (s : Spacing) (p : Point 2) : pair μ X Y = pair μ (X.move Δ s p) (Y.move Δ s p) := by
  have hh : (X.product Y).compact := by
    rintro (i|j)
    · exact hx i
    exact hy j
  exact integral_of_distribution (distribution_move hc hh s p)

theorem pair_invert (hc : ConformalLaw μ Δ) (hx : X.good) (hy : Y.good) :
    pair μ X Y = pair μ (X.invert Δ) (Y.invert Δ) := by
  have hh : (X.product Y).good := by
    rintro (i|j)
    · exact hx i
    exact hy j
  exact integral_of_distribution (distribution_invert hc hh)

theorem square.invert (h : X.square μ) (hc : ConformalLaw μ Δ) (hx : X.good) :
    (X.invert Δ).square μ :=
  square_of_distribution (distribution_invert hc hx) h

theorem square.move (h : X.square μ) (hc : ConformalLaw μ Δ) (hx : X.compact)
    (s : Spacing) (p : Point 2) : (X.move Δ s p).square μ :=
  square_of_distribution (distribution_move hc hx s p) h

theorem square.product (hx : X.square μ) (hy : Y.square μ) :
    Integrable (fun ω => X.apply ω * Y.apply ω) μ.toMeasure := by
  refine (Integrable.add hx hy).mono' (X.continuous_apply.mul Y.continuous_apply).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  change _ ≤ X.apply ω ^ 2 + Y.apply ω ^ 2
  nlinarith only [sq_nonneg (|X.apply ω| - |Y.apply ω|),sq_abs (X.apply ω),
    sq_abs (Y.apply ω),abs_nonneg (X.apply ω),abs_nonneg (Y.apply ω)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row
end
