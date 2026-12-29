module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
import Mathlib.Tactic.Ring

/-! # Stability of a ratio of magnetic coefficients

Bound the coefficient of the ordinary difference at the same radius
as the projection. This yields a relative error estimate for the
coefficient ratio even as the two rows approach one another. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay

open Critical MeasureTheory
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {Δ α c r lo hi ρ M : ℝ} {X Y U : Row} {s : Spacing}

theorem linear (hc : ConformalLaw μ Δ) (hx : X.localCell) (hy : Y.localCell)
    (hu : U.localCell) (hs : X.square μ) (ht : Y.square μ) (hv : U.square μ)
    (s : Spacing) (ρ : ℝ) :
    Sphere.coefficient μ Δ s ((remainder X Y ρ).anchor Δ) (U.anchor Δ) =
      Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ) -
        ρ * Sphere.coefficient μ Δ s (Y.anchor Δ) (U.anchor Δ) := by
  have h₁ := (hs.anchor hc hx.1).move hc (hx.1.anchor Δ) s 0
  have h₂ := (ht.anchor hc hy.1).move hc (hy.1.anchor Δ) s 0
  have h₃ := ((hv.anchor hc hu.1).move hc (hu.1.anchor Δ) s 0).invert hc
    ((hu.inside Δ).good.shrink Δ s)
  have he := Row.pair_join_left h₁ h₂ h₃ 1 (-ρ)
  unfold Sphere.coefficient form
  rw [← mul_div_assoc,← sub_div]
  refine congrArg (· / _) ?_
  rw [one_mul,neg_mul,← sub_eq_add_neg] at he
  exact he

theorem estimate (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.localCell) (hy : Y.localCell) (hu : U.localCell)
    (hs : X.square μ) (ht : Y.square μ) (hv : U.square μ)
    (h : CellPowers μ Δ α c r (remainder X Y 1) U)
    (hd : s.val ≤ r) (hlo : 0 < lo)
    (ha : Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ) ∈ Set.Icc lo hi)
    (hb : Sphere.coefficient μ Δ s (Y.anchor Δ) (U.anchor Δ) ∈ Set.Icc lo hi) :
    ∃ ρ ∈ Set.Icc (lo/hi) (hi/lo),
      Sphere.coefficient μ Δ s ((remainder X Y ρ).anchor Δ) (U.anchor Δ) = 0 ∧
      (ρ-1)^2 ≤ (c * lo^2)⁻¹ * Row.pair μ (remainder X Y 1) (remainder X Y 1) := by
  let a := Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ)
  let b := Sphere.coefficient μ Δ s (Y.anchor Δ) (U.anchor Δ)
  have hb' : 0 < b := hlo.trans_le hb.1
  have hhi : 0 < hi := hb'.trans_le hb.2
  refine ⟨a/b,⟨div_le_div₀ (hlo.trans_le ha.1).le ha.1 hb' hb.2,
    div_le_div₀ hhi.le ha.2 hlo hb.1⟩,?_,?_⟩
  · rw [linear hc hx hy hu hs ht hv]
    exact sub_eq_zero.mpr (div_mul_cancel₀ a hb'.ne').symm
  have he := h.scalar hp hc hd
  have hl : (remainder X Y 1).localCell := hx.join hy _ _
  rw [linear hc hx hy hu hs ht hv,one_mul,Row.pair_anchor hc hl.1 hl.1] at he
  rw [div_sub_one hb'.ne',div_pow,inv_mul_eq_div,← div_div]
  exact div_le_div₀ (div_nonneg (Row.pair_nonneg ..) h.positive.le) he
    (sq_pos_of_pos hlo) (pow_le_pow_left₀ hlo.le hb.1 2)

theorem norm_bound (hx : X.square μ) (hy : Y.bounded)
    (he : (ρ-1)^2 ≤ M * Row.pair μ (remainder X Y 1) (remainder X Y 1)) :
    Row.pair μ (remainder X Y ρ) (remainder X Y ρ) ≤
      (2*(1+M)) * Row.pair μ (remainder X Y 1) (remainder X Y 1) := by
  have ht := hy.square μ
  have hu : Row.pair μ Y Y ≤ 1 := by
    rw [Row.pair_self]
    refine (integral_mono ht (integrable_const 1) (fun ω => ?_)).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hy ω)
  let D := remainder X Y 1
  have hh := remainder_bound (show D.square μ from hx.join ht _ _) ht (ρ-1)
  have ha : Row.pair μ (remainder X Y ρ) (remainder X Y ρ) =
      Row.pair μ (remainder D Y (ρ-1)) (remainder D Y (ρ-1)) := by
    have hω (ω : Field 2) : (remainder X Y ρ).apply ω =
        (remainder D Y (ρ-1)).apply ω := by
      simp only [D,remainder_apply]
      ring
    simp only [Row.pair,hω]
  rw [ha]
  refine hh.trans ?_
  have hm := (mul_le_of_le_one_right (sq_nonneg (ρ-1)) hu).trans he
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) zero_le_two).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay
