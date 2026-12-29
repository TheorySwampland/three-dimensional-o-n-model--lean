module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Form
import Mathlib.Tactic.Linarith

/-! Eliminate the observation-dependent prefactor in a radial
power bound by applying logarithmic convexity to its supremum.
The same argument applies to the optimal residual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open Critical
open Stress.Multiple.Expansion.Window (width)
open Stress (ConformalLaw)
open Row (pair)

variable {A B p r : ℝ}

theorem bound_of_square {S : Set ℝ} (ha : 0 ≤ A) (hb : BddAbove S)
    (h : ∀ x ∈ S, ∃ y ∈ S, x^2 ≤ A*y) {x : ℝ} (hx : x ∈ S) : x ≤ A := by
  by_contra! he
  have hd := le_csSup hb hx
  have hs := he.trans_le hd
  have hn := ha.trans (hs.le)
  have hu : sSup S ≤ Real.sqrt (A * sSup S) := by
    refine csSup_le ⟨x,hx⟩ fun z hz => ?_
    obtain ⟨y,hy,hh⟩ := h z hz
    exact Real.le_sqrt_of_sq_le (hh.trans (mul_le_mul_of_nonneg_left (le_csSup hb hy) ha))
  have hq := (Real.le_sqrt hn (mul_nonneg ha hn)).mp hu
  linarith only [hq,mul_lt_mul_of_pos_right hs (ha.trans_lt hs)]

theorem amplify {f : Spacing → ℝ} (ha : 0 ≤ A) (hr : r ≤ 1)
    (hb : ∀ s : Spacing, s.val ≤ r → f s ≤ B*s.val^p)
    (h : ∀ s : Spacing, s.val ≤ r → (f s)^2 ≤ A * f (width s s))
    (s : Spacing) (hs : s.val ≤ r) : f s ≤ A*s.val^p := by
  let S := (fun t : Spacing => f t / t.val^p) '' {t | t.val ≤ r}
  have hu : BddAbove S := by
    refine ⟨B,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos t.property p)).mpr (hb t ht)
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos s.property p)]
  refine bound_of_square ha hu ?_ (show f s/s.val^p ∈ S from ⟨s,hs,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  have ht' : t.val ≤ r := ht
  refine ⟨_,⟨width t t,(mul_le_of_le_one_left t.property.le (ht'.trans hr)).trans ht',rfl⟩,?_⟩
  change (f t / t.val^p)^2 ≤ A * (f (width t t) / (t.val*t.val)^p)
  rw [div_pow,Real.mul_rpow t.property.le t.property.le,← sq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h t ht') (sq_nonneg _)

theorem Positive.uniform {μ : FieldLaw 2} {Δ : ℝ} {X : Row}
    (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.inside) (hs : X.square μ) (hr : r ≤ 1)
    (hb : ∀ s : Spacing, s.val ≤ r → form μ Δ s X X ≤ B*s.val^p)
    (s : Spacing) (ht : s.val ≤ r) :
    form μ Δ s X X ≤ pair μ X X * s.val^p :=
  amplify (Row.pair_nonneg ..) hr (f := fun s => form μ Δ s X X) hb
    (fun _ h => hp.log_convex hc hx hs (h.trans hr)) s ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
