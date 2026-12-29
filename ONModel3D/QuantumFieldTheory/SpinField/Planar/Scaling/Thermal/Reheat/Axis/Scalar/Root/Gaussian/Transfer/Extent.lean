module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Six times the common two-grid support still has the desired
power of the mesh fraction. The first index depends only on the
design and the exponent, before a thermal realization is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (innerRadius)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable (d : Design) {δ : ℝ}

def extent (a : Spacing) (j : ℕ) :=
  6 * reportRadius (schedule a) 204 d.A (level a (j+1))

theorem extent_one (a : Spacing) (j : ℕ) : 1 ≤ d.extent a j := by
  have he : 1 ≤ reportRadius (schedule a) 204 d.A (level a (j+1)) := by
    rw [reportRadius,schedule_at]
    apply Nat.ceil_pos.mpr
    exact mul_pos (mul_pos (by norm_num) (span_pos a (j+1)))
      (zero_lt_one.trans_le (d.trim_one (j+1)))
  unfold extent
  omega

private theorem reach_at (a : Spacing) (j : ℕ) :
    Grid.Net.reach (span a j) (d.trim j) ≤
      reportRadius (schedule a) 204 d.A (level a j) := by
  rw [reportRadius,schedule_at]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (102:ℝ) ≤ 204) (span_pos a j).le)
    (zero_le_one.trans (d.trim_one j)))

theorem pair_support (b : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :
    DependsOn (d.column b a (j+1) i t - d.column b a j i t) (box (d.extent a j) : Set Site) := by
  have h₁ := d.reach_at a (j+1)
  have h₂ := (d.reach_at a j).trans
    ((adjacent a j).radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  have hl : Grid.Net.reach (span a (j+1)) (d.trim (j+1)) ≤ d.extent a j := by
    unfold extent
    omega
  have hr : Grid.Net.reach (span a j) (d.trim j) ≤ d.extent a j := by
    unfold extent
    omega
  intro σ τ he
  have hx := (d.step_test b a (j+1) i t).support.mono (Finset.coe_subset.mpr
    (Cut.box_subset hl)) he
  have hy := (d.step_test b a j i t).support.mono (Finset.coe_subset.mpr
    (Cut.box_subset hr)) he
  simp only [Pi.sub_apply,column,hx,hy]

theorem relative_size {a : ℕ → Spacing} (ha : Vanishing a) (j : ℕ) :
    Tendsto (fun k => (d.extent (a k) j : ℝ) / innerRadius (a k) 1)
      atTop (𝓝 (9792 * (fraction (j+1) * d.trim (j+1)))) := by
  have hd : Tendsto (fun k => (a k).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ha,Eventually.of_forall fun k => (a k).property⟩)
  have hv : Tendsto (fun k => (a k).val * innerRadius (a k) 1) atTop (𝓝 (1/8)) := by
    refine ((tendsto_nat_floor_mul_div_atTop (by norm_num : (0:ℝ) ≤ 1/8)).comp hd).congr
      fun k => ?_
    simp only [Function.comp_apply,innerRadius,div_inv_eq_mul,mul_comm (a k).val,
      show 1 / 8 * (a k).val⁻¹ = 1 / (8 * (a k).val) by simp only [div_eq_mul_inv,mul_inv,mul_assoc]]
  have he := ((d.radius_limit ha (by norm_num : (0:ℝ) < 204) (j+1)).const_mul 6).div
    hv (by norm_num)
  rw [show (6:ℝ) * (204 * (fraction (j+1) * d.trim (j+1))) / (1/8) =
    9792 * (fraction (j+1) * d.trim (j+1)) by ring] at he
  refine he.congr fun k => ?_
  rw [Pi.div_apply,extent,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm,
    mul_div_mul_left _ _ (a k).property.ne']

private theorem smaller (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ j in atTop, 9792 * (fraction (j+1) * d.trim (j+1)) <
      (fraction j) ^ (1-δ) := by
  have ht := fraction_bound.tendsto_zero.rpow_const
    (Or.inr (half_pos hd).le)
  rw [Real.zero_rpow (half_pos hd).ne'] at ht
  have hs : ∀ᶠ n in atTop, 9792 * (fraction n * d.trim n) <
      (fraction n) ^ (1-δ) := by
    filter_upwards [fraction_bound.absorb hd d.A,
      ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/9792)] with n hn hm
    have hf := fraction_pos n
    rw [← mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hf δ),← Real.rpow_add hf,
      show δ + (1-δ) = 1 by ring,Real.rpow_one]
    change (fraction n)^δ * d.trim n ≤ _ at hn
    have hq := hn.trans_lt hm
    calc
      _ = fraction n * (9792 * ((fraction n)^δ * d.trim n)) := by ring
      _ < fraction n := mul_lt_of_lt_one_right hf (by linarith only [hq])
  have hu : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hu.eventually hs] with j hj
  refine hj.trans_le (Real.rpow_le_rpow (fraction_pos _).le ?_ (sub_nonneg.mpr hd'.le))
  rw [fraction_succ]
  exact half_le_self (fraction_pos _).le

theorem margin (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ j in atTop, ∀ {a : ℕ → Spacing}, Vanishing a →
      ∀ᶠ k in atTop, 4 * d.extent (a k) j ≤ innerRadius (a k) 1 ∧
        ((d.extent (a k) j : ℝ) / innerRadius (a k) 1) ^ (3+δ) ≤
          fraction j ^ (3+δ/2) := by
  have h₁ : 0 < δ/8 := by positivity
  have h₂ : δ/8 < 1 := by linarith only [hd']
  have ht := fraction_bound.tendsto_zero.rpow_const (Or.inr (sub_nonneg.mpr h₂.le))
  rw [Real.zero_rpow (sub_pos.mpr h₂).ne'] at ht
  filter_upwards [d.smaller h₁ h₂,ht.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)] with j hj hj'
  intro a ha
  filter_upwards [(d.relative_size ha j).eventually_le_const hj,
    Tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/8) ha] with k hk hk'
  have hr : 1 ≤ innerRadius (a k) 1 := by
    apply Nat.le_floor
    rw [Nat.cast_one,one_le_div (mul_pos (by norm_num) (a k).property)]
    linarith only [hk']
  constructor
  · have hu := (div_le_iff₀ (Nat.cast_pos.mpr hr)).mp (hk.trans hj')
    exact_mod_cast (show (4:ℝ) * d.extent (a k) j ≤ innerRadius (a k) 1 by linarith only [hu])
  refine (Real.rpow_le_rpow (by positivity) hk (by positivity : 0 ≤ 3+δ)).trans ?_
  rw [← Real.rpow_mul (fraction_pos _).le]
  exact Real.rpow_le_rpow_of_exponent_ge (fraction_pos _) (fraction_le _)
    (by nlinarith only [hd,hd'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
