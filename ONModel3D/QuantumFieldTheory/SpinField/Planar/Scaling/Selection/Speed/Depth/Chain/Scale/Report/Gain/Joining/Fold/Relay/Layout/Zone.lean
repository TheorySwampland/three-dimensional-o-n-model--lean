module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformly choose all scales between the polynomial entrance and
a fixed multiple of the terminal exponential radius. The same lower
threshold works for the center and all one-step subcell centers. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

structure Zone (m N j : ℕ) (p : Site) (R ρ τ r : Spacing) : Prop where
  base : 1 < width m
  exponent : 1 ≤ N
  large : 25*width m ≤ j
  small : R.val ≤ 1/4096
  sensor : 64*ρ.val ≤ R.val
  short : τ.val ≤ 1
  lower : 128*width m*(j:ℝ)^(4*N) ≤ ρ.val*τ.val*r.val
  upper : ‖p‖ + 6*r.val ≤ size m j

variable {m N j : ℕ} {p : Site} {R ρ τ r : Spacing}

theorem available (hm : 1 < width m) (hN : 1 ≤ N)
    (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ R.val) (hτ : τ.val ≤ 1) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Site, ‖p‖ ≤ (width m:ℝ) →
      ∀ r : Spacing, (j:ℝ)^(4*N+8) ≤ r.val → r.val ≤ C*(width m:ℝ)^j →
        Zone m N j p R ρ τ r := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := mul_pos ρ.property τ.property
  filter_upwards [eventually_ge_atTop (25*width m),ht.eventually_ge_atTop
    (128*width m/(ρ.val*τ.val)),ht.eventually_ge_atTop ((width m:ℝ)+6*C)]
    with j hj hl hu p h₀ r h₁ h₂
  have hj₀ : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (by omega)
  refine ⟨hm,hN,hj,hR,hρ,hτ,?_,?_⟩
  · have he := (div_le_iff₀ hp).mp (hl.trans (le_self_pow₀ hj₀ (by decide : 8 ≠ (0:ℕ))))
    refine (mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hp.le)
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [size,Nat.cast_mul,Nat.cast_pow]
  have hw : 1 ≤ (width m:ℝ)^j := one_le_pow₀ (Nat.one_le_cast.mpr hm.le)
  linarith only [h₀,h₂,mul_le_mul_of_nonneg_right hu (pow_nonneg (Nat.cast_nonneg (width m)) j),
    le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (width m)) hw]

namespace Zone

variable (h : Zone m N j p R ρ τ r)

include h

theorem positive : 1 ≤ j := by have := h.large; have := h.base; omega

theorem unit_le : ρ.val ≤ 1 := by linarith only [h.sensor,h.small]

theorem thin : ρ.val*τ.val*r.val ≤ ρ.val*r.val :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ρ.property.le h.short) r.property.le

theorem thick : 64*(ρ.val*r.val) ≤ R.val*r.val := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.sensor r.property.le

theorem margin : 128*(width m:ℝ) ≤ ρ.val*τ.val*r.val :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr h.positive))).trans h.lower

theorem ample : 128 ≤ ρ.val*r.val :=
  (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr (width_pos m))).trans
    (h.margin.trans h.thin)

theorem large_radius : 128 ≤ r.val :=
  h.ample.trans (mul_le_of_le_one_left r.property.le h.unit_le)

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
