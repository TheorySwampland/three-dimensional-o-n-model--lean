module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Flow

/-! The reflected Gram form of a contracted observation is an
ordinary pairing at the square of the scale ratio. Its diagonal
is logarithmically convex under squaring this ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (width)
open Stress (ConformalLaw)
open Row (pair)

def form (μ : FieldLaw 2) (Δ : ℝ) (s : Spacing) (X Y : Row) :=
  pair μ (X.shrink Δ s) ((Y.shrink Δ s).invert Δ)

variable {X Y : Row} {s : Spacing} {μ : FieldLaw 2} {Δ : ℝ}

theorem form_symm (hc : ConformalLaw μ Δ) (hx : X.good) (hy : Y.good)
    (s : Spacing) : form μ Δ s X Y = form μ Δ s Y X :=
  Row.reflected_symm hc (hy.shrink Δ s) (hx.shrink Δ s)

theorem form_unfold (hc : ConformalLaw μ Δ) (hx : X.compact) (hy : Y.good) (s : Spacing) :
    form μ Δ s X Y = pair μ X ((Y.shrink Δ (width s s)).invert Δ) := by
  have hw : width (rev s) s = unit := Subtype.ext (inv_mul_cancel₀ s.property.ne')
  have he := Row.pair_move hc (hx.move Δ s 0)
    (((hy.shrink Δ s).invert Δ).compact) (rev s) 0
  change form μ Δ s X Y = pair μ ((X.shrink Δ s).shrink Δ (rev s))
    (((Y.shrink Δ s).invert Δ).shrink Δ (rev s)) at he
  rw [Row.shrink_shrink,hw,Row.shrink_unit,
    ← Row.shrink_invert (hy.shrink Δ s),Row.shrink_shrink] at he
  exact he

theorem Positive.form_nonneg (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) (hr : s.val ≤ 1) : 0 ≤ form μ Δ s X X :=
  hp.nonneg hc (hx.shrink Δ hr) (hs.move hc hx.good.compact _ _)

theorem Positive.form_sq (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hy : Y.inside) (hs : X.square μ) (ht : Y.square μ)
    (hr : s.val ≤ 1) :
    form μ Δ s X Y ^ 2 ≤ form μ Δ s X X * form μ Δ s Y Y :=
  hp.cauchy hc (hx.shrink Δ hr) (hy.shrink Δ hr)
    (hs.move hc hx.good.compact _ _) (ht.move hc hy.good.compact _ _)

theorem form_le (hc : ConformalLaw μ Δ) (hx : X.good) (hs : X.square μ)
    (s : Spacing) : form μ Δ s X X ≤ pair μ X X := by
  have h₁ := hs.move hc hx.compact s 0
  have h₂ := h₁.invert hc (hx.shrink Δ s)
  have h := Row.pair_sq h₁ h₂
  erw [← Row.pair_invert hc (hx.shrink Δ s) (hx.shrink Δ s),
    ← Row.pair_move hc hx.compact hx.compact,← sq] at h
  exact le_of_sq_le_sq h (Row.pair_nonneg _ _)

theorem Positive.log_convex (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) (hr : s.val ≤ 1) :
    form μ Δ s X X ^ 2 ≤ pair μ X X * form μ Δ (width s s) X X := by
  have hh : (width s s).val ≤ 1 := (mul_le_of_le_one_left s.property.le hr).trans hr
  rw [form_unfold hc hx.good.compact hx.good]
  refine (hp.cauchy hc hx (hx.shrink Δ hh) hs
    (hs.move hc hx.good.compact _ _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (hp.form_nonneg hc hx hs hh)
  simpa only [form,Row.shrink_unit] using form_le hc hx.good hs unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
