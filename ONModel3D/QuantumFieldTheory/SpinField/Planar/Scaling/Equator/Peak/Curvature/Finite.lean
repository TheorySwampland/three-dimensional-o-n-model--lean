module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Definition
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite part of the curvature integral. At a lower cutoff
`exp (-2 n)`, the two possible divergences are multiples of
`exp (3 n)` and `exp n`. Their coefficients need not be specified
to identify the constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology

def density (f : ℝ → ℝ) (s : ℝ) : ℝ := f s * s ^ (-(5 / 2) : ℝ)

def regular (f : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  (f s - (a + b * s)) * s ^ (-(5 / 2) : ℝ)

def lower (n : ℕ) : ℝ := exp (-(2 * (n : ℝ)))

def HasPart (f : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ a b : ℝ, Tendsto (fun n : ℕ => π ^ 2 *
    ((∫ s in Ioi (lower n), density f s) - a * exp (3 * n) - b * exp n)) atTop (𝓝 v)

variable {f : ℝ → ℝ} {a b v w : ℝ}

private theorem vanishing {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => exp (-(c * (n : ℝ)))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

/-- No uniqueness hypothesis on the Taylor coefficients is needed. -/
theorem HasPart.unique (hv : HasPart f v) (hw : HasPart f w) : v = w := by
  obtain ⟨a, b, hv⟩ := hv
  obtain ⟨a', b', hw⟩ := hw
  have hd : Tendsto (fun n : ℕ => (a' - a) * exp (3 * n) + (b' - b) * exp n)
      atTop (𝓝 ((v - w) / π ^ 2)) := by
    refine ((hv.sub hw).div_const (π ^ 2)).congr fun n => ?_
    rw [← mul_sub, mul_div_cancel_left₀ _ (pow_ne_zero _ pi_pos.ne')]
    ring
  have h₁ := hd.mul (vanishing (by norm_num : (0 : ℝ) < 3))
  rw [mul_zero] at h₁
  have h₂ : Tendsto (fun n : ℕ => (a' - a) * exp (3 * n) + (b' - b) * exp n)
      atTop (𝓝 0) → v = w := by
    intro h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (tendsto_nhds_unique hd h)).resolve_right
      (pow_ne_zero _ pi_pos.ne'))
  have ha : a' = a := by
    have hx := (vanishing two_pos).const_mul (b' - b)
    rw [mul_zero] at hx
    have ht := h₁.sub hx
    rw [sub_zero] at ht
    refine sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds (x := a' - a)) (ht.congr fun n => ?_))
    rw [add_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero,
      show (n : ℝ) + -(3 * n) = -(2 * n) by ring]
    ring
  have hb : b' = b := by
    have ht := hd.mul (vanishing one_pos)
    rw [mul_zero] at ht
    refine sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds (x := b' - b)) (ht.congr fun n => ?_))
    rw [ha, sub_self, zero_mul, zero_add, mul_assoc, ← exp_add, one_mul, add_neg_cancel,
      exp_zero, mul_one]
  apply h₂
  simpa only [ha, hb, sub_self, zero_mul, add_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

private theorem lower_exhausts : (⋃ n, Ioi (lower n)) = Ioi 0 := by
  ext s
  rw [mem_iUnion, mem_Ioi]
  constructor
  · rintro ⟨n, hn⟩
    exact (exp_pos _).trans hn
  · intro hs
    exact ((vanishing two_pos).eventually_lt_const hs).exists

theorem integral_affine {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    IntegrableOn (fun s => (a + b * s) * s ^ (-(5 / 2) : ℝ)) (Ioi c) ∧
    (∫ s in Ioi c, (a + b * s) * s ^ (-(5 / 2) : ℝ)) =
      (2 / 3 * a) * c ^ (-(3 / 2) : ℝ) + 2 * b * c ^ (-(1 / 2) : ℝ) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (show -(5 / 2 : ℝ) < -1 by norm_num) hc).const_mul a
  have hj := (integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) hc).const_mul b
  have he : (fun s => (a + b * s) * s ^ (-(5 / 2) : ℝ)) =ᵐ[volume.restrict (Ioi c)]
      fun s => a * s ^ (-(5 / 2) : ℝ) + b * s ^ (-(3 / 2) : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [add_mul, mul_assoc, mul_comm s, ← Real.rpow_add_one (hc.trans hs).ne' (-(5 / 2)),
      show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num]
  refine ⟨(hi.add hj).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi hj, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hc, integral_Ioi_rpow_of_lt (by norm_num) hc,
    show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
  ring

/-- Subtracting the affine terms on the whole positive axis gives the
same finite value as removing the two divergent powers at the origin. -/
theorem hasPart_of_integrable (h : IntegrableOn (regular f a b) (Ioi 0)) :
    HasPart f (π ^ 2 * ∫ s in Ioi 0, regular f a b s) := by
  have hm : Monotone (fun n => Ioi (lower n)) := by
    intro i j hij
    apply Ioi_subset_Ioi
    rw [lower, lower, exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) two_pos.le
  have hi : IntegrableOn (regular f a b) (⋃ n, Ioi (lower n)) := by rwa [lower_exhausts]
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi) hm hi
  rw [lower_exhausts] at ht
  refine ⟨2 / 3 * a, 2 * b, (ht.const_mul _).congr fun n => ?_⟩
  have hp : 0 < lower n := exp_pos _
  obtain ⟨hg, hval⟩ := integral_affine hp a b
  have he : density f = fun s => regular f a b s + (a + b * s) * s ^ (-(5 / 2) : ℝ) := by
    funext s
    rw [density, regular, sub_mul, sub_add_cancel]
  rw [he, integral_add (h.mono_set (Ioi_subset_Ioi hp.le)) hg, hval, lower,
    ← Real.exp_mul, ← Real.exp_mul,
    show -(2 * (n : ℝ)) * -(3 / 2) = 3 * n by ring,
    show -(2 * (n : ℝ)) * -(1 / 2) = n by ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
