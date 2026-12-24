module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moments of positive operators on continuous functions. The largest value
of the quadratic form controls every iterate, and conversely it is read from
the growth of the iterates on a dense set, as in continuity/charge-sum.md,
lines 37–51. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory
open scoped ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)}

structure Positive (μ : Measure Y) (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) : Prop where
  symm : ∀ f g, dot μ f (A g) = dot μ (A f) g
  nonneg : ∀ f, 0 ≤ (dot μ f (A f)).re

namespace Positive

@[instance_reducible] def core (h : Positive μ A) : PreInnerProductSpace.Core ℂ C(Y, ℂ) where
  inner f g := dot μ f (A g)
  conj_inner_symm f g := (dot_conj μ g (A f)).trans (h.symm f g).symm
  re_inner_nonneg := h.nonneg
  add_left f g k := dot_add_left μ f g (A k)
  smul_left f g c := dot_smul_left μ c f (A g)

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem im_eq_zero (h : Positive μ A) (f : C(Y, ℂ)) : (dot μ f (A f)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [dot_conj, h.symm]

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem eq_re (h : Positive μ A) (f : C(Y, ℂ)) :
    dot μ f (A f) = ((dot μ f (A f)).re : ℂ) :=
  Complex.ext rfl (h.im_eq_zero f)

omit [R1Space Y] [SecondCountableTopology Y] in
theorem schwarz (h : Positive μ A) (f g : C(Y, ℂ)) :
    ‖dot μ f (A g)‖^2 ≤ (dot μ f (A f)).re * (dot μ g (A g)).re := by
  let _ := h.core
  have hs := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) f g
  have hn : ‖dot μ g (A f)‖ = ‖dot μ f (A g)‖ := by
    rw [← dot_conj μ (A f) g, RCLike.norm_conj, h.symm]
  change ‖dot μ f (A g)‖ * ‖dot μ g (A f)‖ ≤ (dot μ f (A f)).re * (dot μ g (A g)).re at hs
  rwa [hn, ← sq] at hs

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem one (μ : Measure Y) [IsFiniteMeasure μ] : Positive μ 1 where
  symm _ _ := rfl
  nonneg f := by
    change 0 ≤ (dot μ f f).re
    rw [dot_self, Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _

omit [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem pow_symm (h : Positive μ A) (n : ℕ) (f g : C(Y, ℂ)) :
    dot μ f ((A^n) g) = dot μ ((A^n) f) g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, h.symm, ih, ← mul_apply_eq_comp,
      ← pow_succ, pow_succ']

omit [BorelSpace Y] [SecondCountableTopology Y] in
theorem pow (h : Positive μ A) (n : ℕ) : Positive μ (A^n) where
  symm := h.pow_symm n
  nonneg f := by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · rw [two_mul, pow_add, mul_apply_eq_comp, h.pow_symm]
      exact (one μ).nonneg _
    · rw [show 2*k+1 = k+(k+1) by omega, pow_add, pow_succ', mul_apply_eq_comp,
        h.pow_symm, mul_apply_eq_comp]
      exact h.nonneg _

end Positive

/-- The moments of an operator in a continuous function. -/
def moment (μ : Measure Y) (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) (f : C(Y, ℂ)) (n : ℕ) : ℝ :=
  (dot μ f ((A^n) f)).re

namespace Positive

omit [BorelSpace Y] [SecondCountableTopology Y] in
theorem moment_nonneg (h : Positive μ A) (f : C(Y, ℂ)) (n : ℕ) : 0 ≤ moment μ A f n :=
  (h.pow n).nonneg f

omit [SecondCountableTopology Y] in
theorem moment_sq_le (h : Positive μ A) (f : C(Y, ℂ)) (n : ℕ) :
    (moment μ A f (n+1))^2 ≤ moment μ A f n * moment μ A f (n+2) := by
  have hs := (h.pow n).schwarz f (A f)
  have h1 : (A^(n+1)) f = (A^n) (A f) := by rw [pow_succ, mul_apply_eq_comp]
  have h2 : dot μ (A f) ((A^n) (A f)) = dot μ f ((A^(n+2)) f) := by
    rw [← h.symm, ← h1, ← mul_apply_eq_comp, ← pow_succ']
  rw [h2] at hs
  refine le_trans ?_ hs
  rw [moment, h1, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

omit [SecondCountableTopology Y] in
theorem moment_ratio (h : Positive μ A) (f : C(Y, ℂ)) (n : ℕ) :
    moment μ A f 1 * moment μ A f n ≤ moment μ A f 0 * moment μ A f (n+1) := by
  induction n with
  | zero => exact (mul_comm _ _).le
  | succ n ih =>
    have h0 := h.moment_nonneg f
    rcases (h0 (n+1)).eq_or_lt with he | hp
    · rw [← he, mul_zero]
      exact mul_nonneg (h0 _) (h0 _)
    · refine le_of_mul_le_mul_right ?_ hp
      calc
        moment μ A f 1 * moment μ A f (n+1) * moment μ A f (n+1) =
            moment μ A f 1 * (moment μ A f (n+1))^2 := by ring
        _ ≤ moment μ A f 1 * (moment μ A f n * moment μ A f (n+2)) :=
          mul_le_mul_of_nonneg_left (h.moment_sq_le f n) (h0 1)
        _ = moment μ A f 1 * moment μ A f n * moment μ A f (n+2) := by ring
        _ ≤ moment μ A f 0 * moment μ A f (n+1) * moment μ A f (n+2) :=
          mul_le_mul_of_nonneg_right ih (h0 _)
        _ = moment μ A f 0 * moment μ A f (n+1+1) * moment μ A f (n+1) := by ring

omit [SecondCountableTopology Y] in
theorem moment_pow_le (h : Positive μ A) (f : C(Y, ℂ)) (n : ℕ) :
    (moment μ A f 1)^(n+1) ≤ moment μ A f (n+1) * (moment μ A f 0)^n := by
  have h0 := h.moment_nonneg f
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (moment μ A f 1)^(n+1+1) = moment μ A f 1 * (moment μ A f 1)^(n+1) := by ring
      _ ≤ moment μ A f 1 * (moment μ A f (n+1) * (moment μ A f 0)^n) :=
        mul_le_mul_of_nonneg_left ih (h0 1)
      _ = moment μ A f 1 * moment μ A f (n+1) * (moment μ A f 0)^n := by ring
      _ ≤ moment μ A f 0 * moment μ A f (n+1+1) * (moment μ A f 0)^n :=
        mul_le_mul_of_nonneg_right (h.moment_ratio f (n+1)) (pow_nonneg (h0 0) n)
      _ = moment μ A f (n+1+1) * (moment μ A f 0)^(n+1) := by ring

end Positive

/-- The quadratic form of an operator is bounded by a multiple of the norm. -/
def Bounded (μ : Measure Y) (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ f, moment μ A f 1 ≤ r * moment μ A f 0

namespace Positive

omit [SecondCountableTopology Y] in
theorem moment_succ_le (h : Positive μ A) {r : ℝ} (hr : Bounded μ A r) (f : C(Y, ℂ)) (n : ℕ) :
    moment μ A f (n+1) ≤ r * moment μ A f n := by
  have h0 := h.moment_nonneg
  have h2 (g : C(Y, ℂ)) : moment μ A g 2 ≤ r * moment μ A g 1 := by
    have hs : moment μ A g 2 = moment μ A (A g) 0 := by
      change (dot μ g ((A^2) g)).re = (dot μ (A g) (A g)).re
      rw [← h.symm, pow_two, mul_apply_eq_comp]
    have h3 : moment μ A (A g) 1 = moment μ A g 3 := by
      change (dot μ (A g) ((A^1) (A g))).re = (dot μ g ((A^3) g)).re
      rw [← h.symm, pow_one, pow_succ', pow_two]
      rfl
    rcases (h0 g 2).eq_or_lt with he | hp
    · rw [← he]
      exact mul_nonneg hr.1 (h0 _ _)
    · refine le_of_mul_le_mul_right ?_ hp
      calc
        moment μ A g 2 * moment μ A g 2 = (moment μ A g 2)^2 := (sq _).symm
        _ ≤ moment μ A g 1 * moment μ A g 3 := h.moment_sq_le g 1
        _ ≤ moment μ A g 1 * (r * moment μ A g 2) :=
          mul_le_mul_of_nonneg_left (by rw [← h3, hs]; exact hr.2 (A g)) (h0 _ _)
        _ = r * moment μ A g 1 * moment μ A g 2 := by ring
  have hp (k : ℕ) (g : C(Y, ℂ)) (m : ℕ) : moment μ A ((A^k) g) m = moment μ A g (2*k+m) := by
    change (dot μ ((A^k) g) ((A^m) ((A^k) g))).re = (dot μ g ((A^(2*k+m)) g)).re
    rw [← h.pow_symm, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← pow_add, ← pow_add, show k+m+k = 2*k+m by omega]
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · rw [← hp k f 1, show 2*k = 2*k+0 from rfl, ← hp k f 0]
    exact hr.2 _
  · rw [show 2*k+1+1 = 2*k+2 from rfl, ← hp k f 2, ← hp k f 1]
    exact h2 _

omit [SecondCountableTopology Y] in
theorem moment_le (h : Positive μ A) {r : ℝ} (hr : Bounded μ A r) (f : C(Y, ℂ)) (n : ℕ) :
    moment μ A f n ≤ r^n * moment μ A f 0 := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih =>
    refine (h.moment_succ_le hr f n).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hr.1

omit [SecondCountableTopology Y] in
/-- Geometric growth of the moments bounds the quadratic form. -/
theorem moment_one_le_of_growth (h : Positive μ A) {r C : ℝ} (hr : 0 < r) (f : C(Y, ℂ))
    (hC : ∀ n, moment μ A f n ≤ C * r^n) : moment μ A f 1 ≤ r * moment μ A f 0 := by
  have h0 := h.moment_nonneg f
  by_contra hn
  have hlt := not_le.mp hn
  have hz : 0 < moment μ A f 0 := by
    refine (h0 0).lt_of_ne fun he => ?_
    have hs := h.moment_sq_le f 0
    rw [← he, zero_mul] at hs
    have h1 : moment μ A f 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hs (sq_nonneg _))
    rw [h1, ← he, mul_zero] at hlt
    exact lt_irrefl _ hlt
  let ρ := moment μ A f 1 / (r * moment μ A f 0)
  have hρ : 1 < ρ := (one_lt_div (mul_pos hr hz)).mpr hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / moment μ A f 0) hρ
  have hb := (h.moment_pow_le f n).trans (mul_le_mul_of_nonneg_right (hC (n+1)) (pow_nonneg hz.le n))
  have he : ρ^(n+1) ≤ C / moment μ A f 0 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hz]
    calc
      (moment μ A f 1)^(n+1) * moment μ A f 0 ≤
          C * r^(n+1) * (moment μ A f 0)^n * moment μ A f 0 := mul_le_mul_of_nonneg_right hb hz.le
      _ = C * (r * moment μ A f 0)^(n+1) := by ring
  exact absurd (hn.trans_le (pow_le_pow_right₀ hρ.le n.le_succ)) (not_lt.mpr he)

end Positive

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
