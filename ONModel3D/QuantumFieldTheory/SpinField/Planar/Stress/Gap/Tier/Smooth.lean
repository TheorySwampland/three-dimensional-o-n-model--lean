module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Boundary
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # First derivatives of the normal row

Only a first-order estimate at the puncture and a polynomial majorant
at infinity enter the trace argument.  The sixth power allows every
primary of flux energy at most three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

structure Regular (q : ℝ) (g : Space → ℝ) : Prop where
  diff : ∀ x ≠ 0, DifferentiableAt ℝ g x
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x ≠ 0,
    ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖^6 + ‖x‖ ^ (-2*q-1))

variable {a : Space} {q r : ℝ} {g : Space → ℝ}

theorem even_deriv_zero {f : ℝ → ℝ} {b : ℝ} (hd : HasDerivAt f b 0)
    (he : ∀ x, f (-x) = f x) : b = 0 := by
  have h : HasDerivAt f b (-(0:ℝ)) := by simpa using hd
  have h' : HasDerivAt (fun x => f (-x)) (b * -1) 0 :=
    h.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  simp only [he] at h'
  linarith [hd.unique h']

namespace Chart

variable (c : Chart a)

theorem pt_eq (t : ℝ) (z : Plane) : c.pt t z = t • a + c.pt 0 z := by
  have h : t • a = c.pt t 0 := by
    conv_lhs => rhs; rw [← c.axis]
    simp [pt, pole, ← map_smul, ← WithLp.toLp_smul]
  rw [h, c.add, add_zero, zero_add]

theorem pt_deriv (z : Plane) (t : ℝ) : HasDerivAt (fun s => c.pt s z) a t := by
  rw [show (fun s => c.pt s z) = (fun s => s • a + c.pt 0 z) from funext fun s => c.pt_eq s z]
  simpa using ((hasDerivAt_id' t).smul_const a).add_const (c.pt 0 z)

theorem row_deriv (hd : Regular q g) {z : Plane} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => c.row g s z) (fderiv ℝ g (c.pt t z) a) t :=
  (hd.diff _ (c.ne_of_tangent t hz)).hasFDerivAt.comp_hasDerivAt t (c.pt_deriv z t)

theorem row_even (h : Slice q a g) (he : ∀ x, g (-x) = g x) (z : Plane) (t : ℝ) :
    c.row g (-t) z = c.row g t z := by
  have h' := he (c.pt t (-z))
  rw [c.neg, neg_neg, ← c.turn_pt, h.even] at h'
  exact h'

theorem row_deriv_zero (h : Slice q a g) (he : ∀ x, g (-x) = g x)
    (hd : Regular q g) {z : Plane} (hz : z ≠ 0) : fderiv ℝ g (c.pt 0 z) a = 0 :=
  even_deriv_zero (c.row_deriv hd hz 0) (c.row_even h he z)

private theorem polynomial {t : ℝ} (ht : |t| ≤ 1) (z : Plane) :
    ‖c.pt t z‖^6 ≤ 64 * (1 + ‖z‖^6) := by
  have ht' : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  by_cases hz : ‖z‖ ≤ 1
  · have ha : ‖c.pt t z‖ ≤ 2 := by nlinarith [c.norm_sq t z, norm_nonneg z]
    have hb := pow_le_pow_left₀ (norm_nonneg (c.pt t z)) ha 6
    nlinarith [show 0 ≤ ‖z‖^6 by positivity]
  · have ha : ‖c.pt t z‖ ≤ 2 * ‖z‖ := by nlinarith [c.norm_sq t z, norm_nonneg z]
    have hb := pow_le_pow_left₀ (norm_nonneg (c.pt t z)) ha 6
    rw [mul_pow] at hb
    linarith

theorem row_deriv_bound (hd : Regular q g) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ≠ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖fderiv ℝ g (c.pt t z) a‖ ≤ C * (1 + ‖z‖^6 + ‖z‖ ^ (-2*q-1)) := by
  obtain ⟨B,hB,hb⟩ := hd.bound
  refine ⟨65*B, by positivity, fun z hz t ht => ?_⟩
  have hp := (fderiv ℝ g (c.pt t z)).le_opNorm a
  rw [c.unit, mul_one] at hp
  have hn : ‖c.pt t z‖ ^ (-2*q-1) ≤ ‖z‖ ^ (-2*q-1) :=
    Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (c.tangent_le t z) (by linarith)
  refine hp.trans ((hb _ (c.ne_of_tangent t hz)).trans ?_)
  rw [mul_comm (65:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  linarith [c.polynomial ht z, show 0 ≤ ‖z‖^6 by positivity,
    show 0 ≤ ‖z‖ ^ (-2*q-1) by positivity]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
