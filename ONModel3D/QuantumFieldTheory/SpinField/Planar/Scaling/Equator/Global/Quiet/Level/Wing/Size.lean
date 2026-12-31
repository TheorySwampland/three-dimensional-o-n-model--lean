module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose the outer display scale once, before the chamber
radius. The same hinge estimate then applies at each smaller
scale, both at the reverse tips and on the reference circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Filter
open Pivot.Tent (angle turn tip chip width arm)
open scoped Topology

structure Size (l₀ δ t L : ℝ) : Prop where
  outer : t ∈ Ioc (0:ℝ) l₀
  anchor : t ∈ Icc (10^16*L) arm
  small : L ∈ Ioc (0:ℝ) (1/10^80)
  reserve : L ≤ δ
  reference : Pivot.Tent.width L ≤ δ*t^2
  cost : Pivot.Tent.width L ≤ L*t^2

variable {l₀ δ t L w C : ℝ}

theorem sizes (hl : 0 < l₀) (hd : 0 < δ) :
    ∃ t, ∀ᶠ L : ℝ in 𝓝[>] 0, Size l₀ δ t L := by
  let t := min l₀ arm
  have ht : 0 < t := lt_min hl (by norm_num [arm,Pivot.Tent.outer])
  have h₁ : ∀ᶠ L : ℝ in 𝓝[>] 0, L < t/10^16 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  have h₂ : ∀ᶠ L : ℝ in 𝓝[>] 0, L < 1/10^80 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  have h₃ : ∀ᶠ L : ℝ in 𝓝[>] 0, L < δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  have h₄ : ∀ᶠ L : ℝ in 𝓝[>] 0, L < t^2/10^25 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  refine ⟨t,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃,h₄] with L hp h₁' h₂' h₃' h₄'
  have hp' : 0 < L := hp
  have hi : Pivot.Tent.width L ≤ L*t^2 := by
    unfold Pivot.Tent.width
    linarith only [mul_le_mul_of_nonneg_left h₄'.le hp'.le]
  exact ⟨⟨ht,min_le_left ..⟩,⟨by linarith only [h₁'],min_le_right ..⟩,
    ⟨hp',h₂'.le⟩,h₃'.le,hi.trans (mul_le_mul_of_nonneg_right h₃'.le (sq_nonneg t)),hi⟩

namespace Size

variable (h : Size l₀ δ t L)
include h

theorem shrink (hw : w ∈ Ioc 0 L) : Size l₀ δ t w := by
  refine ⟨h.outer,⟨by linarith only [hw.2,h.anchor.1],h.anchor.2⟩,
    ⟨hw.1,hw.2.trans h.small.2⟩,hw.2.trans h.reserve,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2 2)
      (by norm_num : (0:ℝ) ≤ 10^25)).trans h.reference
  have hh : 10^25*L ≤ t^2 := by
    apply le_of_mul_le_mul_left _ h.small.1
    have hu := h.cost
    unfold Pivot.Tent.width at hu
    linarith only [hu]
  unfold Pivot.Tent.width
  linarith only [mul_le_mul_of_nonneg_left hh hw.1.le,
    mul_le_mul_of_nonneg_left hw.2 hw.1.le]

theorem unit : L ∈ Ioc (0:ℝ) 1 := ⟨h.small.1,h.small.2.trans (by norm_num)⟩

theorem short : chip L/2 ∈ Ioc 0 l₀ :=
  ⟨div_pos (div_pos h.small.1 (by norm_num)) two_pos,by
    unfold chip
    linarith only [h.small.1,h.anchor.1,h.outer.2]⟩

theorem tip_price : 4*tip L ≤ δ*(chip L/2)^2 := by
  have hi : 16*chip L ≤ δ := by unfold chip; linarith only [h.small.1,h.reserve]
  unfold tip
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (chip L))]

theorem reverse_cost (hC : 0 ≤ C) :
    C*((4*tip L)/(chip L/2)^2 * log ((chip L/2)/(4*tip L))) ≤ 200*C*weight L := by
  have hp := h.small.1
  have hs : 0 < chip L := by unfold chip; positivity
  have he : 4*tip L/(chip L/2)^2 = 16*chip L := by
    unfold tip
    field_simp
    ring
  have hh : (chip L/2)/(4*tip L) ≤ exp 1/tip L := by
    have ht : 0 < tip L := by unfold tip; positivity
    rw [div_le_div_iff₀ (by positivity) ht]
    have hi : chip L/2 ≤ 4*exp 1 := by
      unfold chip
      linarith only [h.unit.2,Real.add_one_le_exp 1]
    linarith only [mul_le_mul_of_nonneg_right hi ht.le]
  have hi := (log_le_log (by unfold tip; positivity) hh).trans (tip_log h.unit)
  rw [he]
  have hw := mul_nonneg hC (weight_pos h.unit).le
  unfold weight at hw ⊢
  unfold chip
  unfold chip at hi
  linarith only [hw,mul_le_mul_of_nonneg_left hi (mul_nonneg hC hp.le)]

theorem outer_cost (hC : 0 ≤ C) :
    C*(Pivot.Tent.width L/t^2 * log (t/Pivot.Tent.width L)) ≤ 200*C*weight L := by
  have hp := h.small.1
  have ht := h.outer.1
  have hi : t/Pivot.Tent.width L ≤ exp 1/tip L := by
    have hu : tip L ≤ Pivot.Tent.width L := by
      unfold tip chip Pivot.Tent.width
      linarith only [mul_le_mul_of_nonneg_right h.unit.2 (sq_nonneg L),sq_nonneg L]
    have hh : t ≤ exp 1 := h.anchor.2.trans
      ((by norm_num [arm,Pivot.Tent.outer] : arm ≤ 1).trans (one_le_exp (by norm_num)))
    rw [div_le_div_iff₀ (by unfold Pivot.Tent.width; positivity) (by unfold tip chip; positivity)]
    exact mul_le_mul hh hu (by unfold tip chip; positivity) (exp_pos _).le
  have hl := (log_le_log (by unfold Pivot.Tent.width; positivity) hi).trans (tip_log h.unit)
  have hr : Pivot.Tent.width L/t^2 ≤ L := (div_le_iff₀ (by positivity)).mpr h.cost
  have hm : 0 ≤ log (exp 1/L) := log_nonneg
    ((le_div_iff₀ hp).mpr (by rw [one_mul]; exact h.unit.2.trans (one_le_exp (by norm_num))))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (by unfold Pivot.Tent.width; positivity : 0 ≤ Pivot.Tent.width L/t^2)) hC).trans ?_
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hC hm)]

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
