module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Trade

/-! Use a common cap at the original scale in each layer, and
perform the average over centers before changing scales. No positive
lower bound on the distant-end response is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical Filter NonGaussian NonGaussian.Bridge
open Ring.Patch (fixed magnet tendsto_magnet)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {g : Bridge.Graph V E} {p : V → Site} {P : Site → V} {x : V} {S : Finset V}
    {β H K C : ℝ} {s r D n : ℕ}

theorem Arm.zone_bound (ha : Arm g p S β H s) (hr : 16*r ≤ s)
    {z : Site} (hz : z ∈ zone s r) {t : ℝ} (ht : 0 ≤ t)
    (y : V) (hy : p y-z ∈ box (3*r)) : magnet g y S t ≤ H * level β s := by
  obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp hz
  have h : (16:ℝ)*r ≤ s := by exact_mod_cast hr
  have hw := mem_box_norm.mp hy
  push_cast at hw
  refine (magnet_le_fixed _ _ _ ht).trans (ha y ?_ ?_)
  · have hn := norm_le_norm_sub_add z (p y)
    rw [norm_sub_rev] at hn
    linarith only [hn,hw,hl,h,Nat.cast_nonneg (α:=ℝ) r]
  · linarith only [hu,hw,norm_le_norm_sub_add (p y) z]

theorem Local.summed (h : Local g p x S s) (ha : Arm g p S β H s)
    (hh : Trial g p P x S β K s r) (hb : β ∈ Set.Ioc 0 betaChi)
    (hH : 0 < H) (hK : 0 ≤ K) (hr : 1 ≤ r) (hl : 16*r ≤ s)
    (hn : n*(16*r) ≤ s) (hd : 3*s ≤ D) (hv : H * level β s ≤ level β r) :
    (n:ℝ) * (((box r).card:ℝ) * fixed g x S) * level β r ^ 2 ≤
      K * (∑ y ∈ box D, response g 1 x (P y)) * (H * level β s) := by
  have hf := mul_pos hH (level_pos hb (show 1 ≤ s by omega))
  refine le_of_tendsto ((((tendsto_magnet g x S).const_mul
    ((box r).card:ℝ)).const_mul (n:ℝ)).mul_const (level β r ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (mul_le_mul_of_nonneg_right (h.sweep hr hl hn (ht := ht)) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun z hz =>
    hh z hz t ht _ hf hv (ha.zone_bound hl hz ht)).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_row g P x r hd) hK) hf.le

theorem Local.exchange (h : Local g p x S s) (ha : Arm g p S β H s)
    (hh : Trial g p P x S β K s r) (hb : β ∈ Set.Ioc 0 betaChi)
    (hH : 0 < H) (hK : 0 ≤ K) (hr : 1 ≤ r) (hl : 16*r ≤ s)
    (hd : 3*s ≤ D) (hv : H^2 * slidingConstant * r ≤ s)
    (hC : 0 ≤ C) (hq : quotient β s ≤ C * quotient β r) :
    fixed g x S * Wire.weight β s ≤
      32*C*K*H * ∑ y ∈ box D, response g 1 x (P y) := by
  let n := s / (16*r)
  have hp : 0 < 16*r := by positivity
  have h₀ : 1 ≤ n := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hl)
  have hn : n*(16*r) ≤ s := by
    rw [mul_comm]
    exact Nat.mul_div_le s _
  have hu : s ≤ n*(32*r) := by
    have h₁ : s < (n+1)*(16*r) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have h₂ := Nat.mul_le_mul_right (16*r) (show n+1 ≤ 2*n by omega)
    exact (h₁.le.trans h₂).trans_eq (by ring)
  exact trade hb (by omega) hr hC (fixed_nonneg ..) hq hu
    (h.summed ha hh hb hH hK hr hl hn hd (level_slide hb hr (by omega) hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
