module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Adjacent

/-! The rounded support of each fixed dyadic report pair lies
inside an arbitrarily small physical box once the report index
is large and the lattice limit is taken at that index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Contact (innerRadius)

theorem fraction_bound : ReportScaleBound fraction (Real.log 2) 1 := by
  have hl := Real.log_pos one_lt_two
  refine ⟨hl,one_pos,Eventually.of_forall fraction_pos,Eventually.of_forall fun j => ?_⟩
  rw [fraction,one_div,inv_inv,Real.log_pow,Real.rpow_one,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg j)) hl.le

variable {a : ℕ → Spacing} {C s : ℝ} (d : Design)

theorem radius_limit (ha : Vanishing a) (hC : 0 < C) (j : ℕ) :
    Tendsto (fun k => (a k).val *
      (reportRadius (schedule (a k)) C d.A (level (a k) j) : ℝ))
      atTop (𝓝 (C * (fraction j * d.trim j))) := by
  let t k := C * span (a k) j * d.trim j
  have ht : 0 < d.trim j := zero_lt_one.trans_le (d.trim_one j)
  have hg : Tendsto t atTop atTop :=
    ((span_large ha j).const_mul_atTop hC).atTop_mul_const ht
  have hh := ((span_physical ha j).const_mul C).mul_const (d.trim j)
  have he := hh.mul (tendsto_nat_ceil_div_atTop.comp hg)
  rw [mul_one,mul_assoc C] at he
  refine he.congr fun k => ?_
  have hp : 0 < t k := mul_pos (mul_pos hC (span_pos _ _)) ht
  have hr : reportRadius (schedule (a k)) C d.A (level (a k) j) = ⌈t k⌉₊ := by
    unfold reportRadius
    rw [schedule_at]
    rfl
  rw [hr]
  change C * ((a k).val * span (a k) j) * d.trim j * ((⌈t k⌉₊:ℝ) / t k) = _
  rw [show C * ((a k).val * span (a k) j) * d.trim j = (a k).val * t k by unfold t; ring,
    mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem radius_inside (ha : Vanishing a) (hC : 0 < C) (K : ℕ) (hs : 0 < s) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop, K * reportRadius (schedule (a k)) C d.A
      (level (a k) j) ≤ innerRadius (a k) s := by
  have ht := ((fraction_bound.tendsto_width_ratio d.A).const_mul C).const_mul (K:ℝ)
  rw [mul_zero,mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by positivity : 0 < s/8)] with j hj
  have h := (d.radius_limit ha hC j).const_mul (K:ℝ)
  filter_upwards [h.eventually_lt_const hj] with k hk
  apply Nat.le_floor
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 8) (a k).property),Nat.cast_mul]
  linarith only [hk]

theorem step_inside (ha : Vanishing a) (hs : 0 < s) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      Grid.Net.reach (span (a k) j) (d.trim j) ≤ innerRadius (a k) s := by
  filter_upwards [d.radius_inside ha (by norm_num : (0:ℝ) < 102) 1 hs] with j hj
  filter_upwards [hj] with k hk
  rw [one_mul,reportRadius,schedule_at] at hk
  exact hk

theorem paired (ha : Vanishing a) (hs : 0 < s) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∃ N : Mesh.Root.Nets, N.k = d.k ∧ N.D = d.height ∧
      N.Scheduled (schedule (a k)) d.A (level (a k) j) (level (a k) (j+1)) ∧
      6 * N.reach ≤ innerRadius (a k) s := by
  have hr := d.radius_inside ha (by norm_num : (0:ℝ) < 204) 6 hs
  have hsuc : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hsuc.eventually hr] with j hj
  filter_upwards [hj,(span_large ha j).eventually_ge_atTop (4 * d.k),
    (span_large ha (j+1)).eventually_ge_atTop (4 * d.k)] with k hk hn hm
  rw [← length_at] at hn hm
  obtain ⟨N,hk',hd,hN⟩ := Mesh.Root.Nets.scheduled_exists d.k d.hk d.height
    (adjacent (a k) j) d.hA hn hm
  exact ⟨N,hk',hd,hN,by rw [hN.reach_eq]; exact hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
