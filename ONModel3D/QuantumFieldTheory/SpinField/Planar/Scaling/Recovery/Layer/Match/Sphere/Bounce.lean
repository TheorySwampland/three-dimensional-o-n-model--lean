module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Translate
import Mathlib.Tactic.Linarith

/-! Successive reflections between disjoint balls produce a
convex sequence of radial pairings bounded above by the original
second moment. The first difference is therefore nonpositive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open Critical QFTInfra.Foundation
open Stress (ConformalLaw)
open Row (pair)

variable {μ : FieldLaw 2} {Δ : ℝ} {X Y : Row} {p : Point 2}

theorem Positive.translated_sq (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hy : Y.inside) (hs : X.square μ) (ht : Y.square μ)
    (hd : 2 ≤ ‖p‖) :
    pair μ X (Y.translate Δ p) ^ 2 ≤ pair μ X (X.invert Δ) *
      pair μ (Y.bounce Δ p) ((Y.bounce Δ p).invert Δ) := by
  have h := hp.cauchy hc hx (hy.bounce Δ hd) hs (ht.bounce hc hy hd)
  have he : (Y.bounce Δ p).invert Δ = Y.translate Δ p :=
    Row.invert_invert (hy.translate_good Δ hd) Δ
  rw [he] at h ⊢
  exact h

private theorem convex_first (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) (hd : 2 ≤ ‖p‖) :
    2 * pair μ (X.bounce Δ p) ((X.bounce Δ p).invert Δ) ≤ pair μ X (X.invert Δ) +
      pair μ ((X.bounce Δ p).bounce Δ (-p)) (((X.bounce Δ p).bounce Δ (-p)).invert Δ) := by
  have he : (X.bounce Δ p).invert Δ = X.translate Δ p :=
    Row.invert_invert (hx.translate_good Δ hd) Δ
  have hy := hx.bounce Δ hd
  have ht := hs.bounce hc hx hd
  have hm : 2 ≤ ‖-p‖ := by rwa [norm_neg]
  have ht' := hp.translated_sq hc hx hy hs ht hm
  have hr : pair μ (X.bounce Δ p) ((X.bounce Δ p).invert Δ) =
      pair μ X ((X.bounce Δ p).translate Δ (-p)) := by
    rw [he,Row.pair_symm,Row.pair_move hc (hx.translate_good Δ hd).compact
      hy.good.compact unit (-p)]
    change pair μ ((X.translate Δ p).translate Δ (-p)) _ = _
    rw [Row.translate_translate,add_neg_cancel,Row.translate_zero]
    rfl
  rw [hr]
  have ha := hp.nonneg hc hx hs
  have hb := hp.nonneg hc (hy.bounce Δ hm) (ht.bounce hc hy hm)
  generalize pair μ X (X.invert Δ) = a at *
  generalize pair μ ((X.bounce Δ p).bounce Δ (-p))
    (((X.bounce Δ p).bounce Δ (-p)).invert Δ) = c at *
  apply le_of_sq_le_sq
  · linarith only [ht',sq_nonneg (a-c)]
  exact add_nonneg ha hb

private theorem slope_bound (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) (hd : 2 ≤ ‖p‖) (n : ℕ) :
    pair μ (X.bounce Δ p) ((X.bounce Δ p).invert Δ) +
      n * (pair μ (X.bounce Δ p) ((X.bounce Δ p).invert Δ) - pair μ X (X.invert Δ)) ≤
      pair μ X X := by
  induction n generalizing X p with
  | zero =>
    have h := form_le hc (hx.bounce Δ hd).good (hs.bounce hc hx hd) unit
    simpa only [Nat.cast_zero,zero_mul,add_zero,form,Row.shrink_unit,
      Row.pair_bounce hc hx hd] using h
  | succ n ih =>
    have hm : 2 ≤ ‖-p‖ := by rwa [norm_neg]
    have hi := ih (hx.bounce Δ hd) (hs.bounce hc hx hd) hm
    rw [Row.pair_bounce hc hx hd] at hi
    have hh := convex_first hp hc hx hs hd
    rw [Nat.cast_succ]
    linarith only [hi,hh,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

theorem Positive.bounce_le (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) (hd : 2 ≤ ‖p‖) :
    pair μ (X.bounce Δ p) ((X.bounce Δ p).invert Δ) ≤ pair μ X (X.invert Δ) := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt ((pair μ X X - pair μ (X.bounce Δ p)
    ((X.bounce Δ p).invert Δ)) / (pair μ (X.bounce Δ p) ((X.bounce Δ p).invert Δ) -
      pair μ X (X.invert Δ)))
  linarith only [(div_lt_iff₀ (sub_pos.mpr hh)).mp hn,slope_bound hp hc hx hs hd n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
