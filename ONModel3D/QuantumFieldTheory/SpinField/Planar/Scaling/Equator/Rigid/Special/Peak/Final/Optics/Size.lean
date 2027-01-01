module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Price
import Mathlib.Tactic.FieldSimp

/-! Separate a signed direction into two normalized
nonnegative increments on the very same support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

open Source.Decay (density unit positive)

def charge := 1 + ∫ y, density y

theorem charge_one : 1 ≤ charge :=
  le_add_of_nonneg_right (integral_nonneg fun y => (positive y).le)

structure Size (f : Point 2 → ℝ) (C : ℝ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  nonnegative : 0 ≤ C
  bound : ∀ y, |f y| ≤ C*density y
  regular : ∀ y, ‖y‖ ≤ 1 → |f y - f 0| ≤ C*√‖y‖

variable {f : Point 2 → ℝ}

theorem Size.neg (h : Size f C) : Size (-f) C := by
  refine ⟨h.continuous.neg,h.compact.neg,h.nonnegative,fun y => ?_,fun y hy => ?_⟩
  · rw [Pi.neg_apply,abs_neg]
    exact h.bound y
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact h.regular y hy

def up (f : Point 2 → ℝ) (R : ℝ) (y : Point 2) := max (f y / R) 0

theorem Size.increment (h : Size f C) (hr : C*charge ≤ R) : Single.Increment (up f R) := by
  have hc := h.nonnegative
  have he := (le_mul_of_one_le_right hc charge_one).trans hr
  have hp := hc.trans he
  have hi : C / R ≤ 1 := div_le_one_of_le₀ he hp
  have hh : Continuous (up f R) := (h.continuous.div_const R).max continuous_const
  have hk : HasCompactSupport (up f R) :=
    HasCompactSupport.of_support_subset_isCompact h.compact fun y hy =>
      by_contra fun hx => hy (by simp [up,image_eq_zero_of_notMem_tsupport hx])
  have hb (y : Point 2) : up f R y ≤ C/R * density y := by
    unfold up
    refine max_le ?_ (mul_nonneg (div_nonneg hc hp) (positive y).le)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (h.bound y)) hp

  have hm : Integrable (up f R) := hh.integrable_of_hasCompactSupport hk
  refine ⟨⟨⟨hm,hk⟩,fun y => ⟨le_max_right ..,(hb y).trans
    ((mul_le_of_le_one_left (positive y).le hi).trans (unit y))⟩⟩,?_,?_⟩
  · have hd : Integrable density :=
      Equator.Quiet.Sphere.weight_integrable (by norm_num : (3/2:ℝ) < 2)
    refine (integral_mono hm (hd.const_mul (C/R)) hb).trans ?_
    rw [integral_const_mul,div_mul_eq_mul_div]
    exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hc).trans hr) hp
  intro y hy
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [← sub_div,abs_div,abs_of_nonneg hp,← sqrt_eq_rpow]
  exact (div_le_div_of_nonneg_right (h.regular y hy) hp).trans
    (by rw [← div_mul_eq_mul_div]; exact mul_le_of_le_one_left (sqrt_nonneg _) hi)

theorem Size.split (h : Size f C) (hr : C*charge ≤ R) :
    ∃ u v, Single.Increment u ∧ Single.Increment v ∧ f = R • (u-v) := by
  refine ⟨up f R,up (-f) R,h.increment hr,h.neg.increment hr,?_⟩
  funext y
  simp only [up,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.neg_apply,neg_div,
    max_zero_sub_max_neg_zero_eq_self]
  by_cases he : R = 0
  · have hc := h.nonnegative
    have hi := (le_mul_of_one_le_right hc charge_one).trans hr
    have hz := le_antisymm (hi.trans_eq he) hc
    have hh := h.bound y
    rw [hz,zero_mul,abs_nonpos_iff] at hh
    rw [he,zero_mul,hh]
  field_simp

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
