module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Scale
import Mathlib.Tactic.Ring

/-! The two charges predict the same exterior tests. Subtraction
therefore preserves the improved power even for a signed combination.
The ordinary norm bound is only used after taking the radial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open Critical
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {X Y U : Row} {Δ α c r lo hi A B t p : ℝ} {s : Spacing}

theorem sub_pair (hx : X.square μ) (hy : Y.square μ) (hu : U.square μ) (a : ℝ) :
    Row.pair μ (remainder X Y a) U = Row.pair μ X U - a * Row.pair μ Y U := by
  rw [remainder,Row.pair_join_left hx hy hu,one_mul,neg_mul,sub_eq_add_neg]

theorem Dual.sub (h : Dual μ Δ s X (A*t)) (g : Dual μ Δ s Y (A*t))
    (hc : ConformalLaw μ Δ) (hx : X.square μ) (hy : Y.square μ) (a : ℝ) :
    Dual μ Δ s (remainder X Y a) ((A+|a| * A)*t) := by
  intro Z hz hs
  rw [sub_pair hx hy (hs.remote hc hz s)]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (h Z hz hs) (mul_le_mul_of_nonneg_left (g Z hz hs)
    (abs_nonneg a))).trans_eq (by ring)

theorem Radial.sub (h : Radial μ Δ α r lo hi A B X U) (g : Radial μ Δ α r lo hi A B Y U)
    (hc : ConformalLaw μ Δ) (hlo : 0 < lo) (hx : X.square μ) (hy : Y.square μ)
    (hu : U.square μ) (a : ℝ) :
    Radial μ Δ α r (-(hi+|a| * hi)) (hi+|a| * hi) (A+|a| * A) (B+|a| * B)
      (remainder X Y a) U := by
  intro s hs
  obtain ⟨hX,b,hb,hb'⟩ := h s hs
  obtain ⟨hY,d,hd,hd'⟩ := g s hs
  have he := hb'.sub hd' hc (hx.join hu _ _) (hy.join hu _ _) a
  refine ⟨hX.sub hY hc hx hy a,b-a*d,abs_le.mp ?_,?_⟩
  · refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (hlo.trans_le hb.1),abs_of_pos (hlo.trans_le hd.1)]
    exact add_le_add hb.2 (mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _))
  intro Z hz hZ
  have hh (ω : Field 2) :
      (remainder (remainder X Y a) U (b-a*d)).apply ω =
        (remainder (remainder X U b) (remainder Y U d) a).apply ω := by
    simp only [remainder_apply]
    ring
  simpa only [Row.pair,hh] using he Z hz hZ

theorem Dual.self (h : Dual μ Δ s X (A*t)) (hc : ConformalLaw μ Δ)
    (hx : X.localCell) (hs : X.square μ) :
    form μ Δ s (X.anchor Δ) (X.anchor Δ) ≤ (A * Real.sqrt (Row.pair μ X X)) * t := by
  rw [Row.form_anchor hc hx.1 hx]
  exact ((le_abs_self _).trans (h X hx hs)).trans_eq (mul_right_comm ..)

theorem Radial.powers (h : Radial μ Δ α r lo hi A B X U)
    (hc : ConformalLaw μ Δ) (hB : 0 ≤ B)
    (hx : X.localCell) (hu : U.localCell) (hs : X.square μ) (hv : U.square μ)
    (hc₀ : 0 < c) (hr : r ≤ 1)
    (href : ∀ s : Spacing, s.val ≤ r →
      c * s.val^(2*Δ) ≤ form μ Δ s (U.anchor Δ) (U.anchor Δ)) :
    CellPowers μ Δ α c r X U := by
  let M := max (-lo) hi
  let N := 2*(Row.pair μ X X + M^2*Row.pair μ U U)
  refine ⟨hx.inside Δ,hu.inside Δ,hs.anchor hc hx.1,hv.anchor hc hu.1,hc₀,hr,href,
    ⟨_,fun s ht => (h s ht).1.self hc hx hs⟩,B*Real.sqrt N,?_⟩
  intro s ht
  obtain ⟨b,hb,hb'⟩ := (h s ht).2
  have hb₁ : |b| ≤ M := abs_le.mpr
    ⟨(neg_le.mp (le_max_left (-lo) hi)).trans hb.1,hb.2.trans (le_max_right _ _)⟩
  have hb₂ : b^2 ≤ M^2 := (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) hb₁ 2)
  have hb₃ : Row.pair μ (remainder X U b) (remainder X U b) ≤ N :=
    (remainder_bound hs hv b).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb₂ (Row.pair_nonneg ..))) zero_le_two)
  refine ⟨b,(hb'.self hc (hx.join hu _ _) (hs.join hv _ _)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hb₃) hB) (Real.rpow_nonneg s.property.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
