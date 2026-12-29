module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Bounce

/-! The ordinary pairing between two separated observations is
controlled by the radial forms at any scale for which the two
translated unit balls have disjoint interiors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open Critical QFTInfra.Foundation
open Stress (ConformalLaw)
open Row (pair)

variable {μ : FieldLaw 2} {Δ : ℝ} {X Y : Row} {s : Spacing} {p : Point 2}

theorem Positive.separated_sq (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hy : Y.inside) (hs : X.square μ) (ht : Y.square μ)
    (hd : 2 ≤ ‖p‖) :
    pair μ X (Y.translate Δ p) ^ 2 ≤ pair μ X (X.invert Δ) * pair μ Y (Y.invert Δ) :=
  (hp.translated_sq hc hx hy hs ht hd).trans
    (mul_le_mul_of_nonneg_left (hp.bounce_le hc hy ht hd) (hp.nonneg hc hx hs))

theorem Positive.pair_sq (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hy : Y.inside) (hs : X.square μ) (ht : Y.square μ)
    (hr : s.val ≤ 1) (hd : 2 ≤ s.val * ‖p‖) :
    pair μ X (Y.translate Δ p) ^ 2 ≤ form μ Δ s X X * form μ Δ s Y Y := by
  have hm : 2 ≤ ‖s.val • p‖ := by
    rwa [norm_smul,Real.norm_of_nonneg s.property.le]
  have he := Row.pair_move hc hx.good.compact (hy.good.compact.move Δ unit p) s 0
  change pair μ X (Y.translate Δ p) = pair μ (X.shrink Δ s)
    ((Y.translate Δ p).shrink Δ s) at he
  rw [he,Row.shrink_translate]
  exact hp.separated_sq hc (hx.shrink Δ hr) (hy.shrink Δ hr)
    (hs.move hc hx.good.compact _ _) (ht.move hc hy.good.compact _ _) hm

theorem Positive.pair_abs (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ)
    (hr : s.val ≤ 1) (hd : 2 ≤ s.val * ‖p‖) :
    |pair μ X (X.translate Δ p)| ≤ form μ Δ s X X := by
  apply le_of_sq_le_sq _ (hp.form_nonneg hc hx hs hr)
  rw [sq_abs,sq (form ..)]
  exact hp.pair_sq hc hx hx hs hs hr hd

theorem Row.pair_translate (hc : ConformalLaw μ Δ) (hx : X.compact) (hy : Y.compact)
    (p q : Point 2) : pair μ (X.translate Δ p) (Y.translate Δ q) =
      pair μ X (Y.translate Δ (q - p)) := by
  have he := Row.pair_move hc (hx.move Δ unit p) (hy.move Δ unit q) unit (-p)
  change pair μ (X.translate Δ p) (Y.translate Δ q) =
    pair μ ((X.translate Δ p).translate Δ (-p)) ((Y.translate Δ q).translate Δ (-p)) at he
  rwa [Row.translate_translate,Row.translate_translate,add_neg_cancel,Row.translate_zero,
    ← sub_eq_add_neg] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
