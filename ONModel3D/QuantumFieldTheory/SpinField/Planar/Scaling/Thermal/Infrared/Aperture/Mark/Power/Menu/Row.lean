module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Full
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average a bound for a fixed pair of ordinary endpoints over
their common window. The constant axial term pays exactly one unit.
For the second term, translation into the doubled box and sliding
use the free state at the temperature of this row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (clock window)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal Classical

variable {v N i n m : ℕ} {C : ℝ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open NonGaussian.Long.Cone.Order
open Current.Twist.Row.Aperture.Chosen (ends sum_weight window_sum)
open Length (g)

def cost (h : Bounds) : ℝ := 1 + 4 * slidingConstant * h.c⁻¹

theorem cost_pos (h : Bounds) : 0 < cost h := by
  have := h.hc
  have := slidingConstant_pos
  unfold cost
  positivity

private theorem row (v : ℕ) (a : Site) (ha : a ∈ box (2^v)) :
    (∑ b ∈ box (2^v), twoPoint ν (b-a)) ≤ boxSum ν (2*2^v) := by
  refine Finset.sum_le_sum_of_injOn (fun b : Site => b-a)
    (fun _ _ _ _ h => sub_left_inj.mp h) ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => (Length.Return.Active.band τ).twoPoint_nonneg _)
  intro z hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hb)
    (Critical.mem_box_norm.mp ha))

private theorem paid (h : Bounds) (hv : (2:ℝ)^v * Thermal.m τ ≤ 1) :
    Contact.unit ν v * (∑ e ∈ window v, (g τ v + twoPoint ν (e.2-e.1))) ≤ cost h := by
  have hax := (Length.Return.Active.band τ).axial_pos (2^v)
  have hcard : 0 < ((box (2^v)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have h₁ := h.density τ τ.property (2^v) (one_le_pow₀ one_le_two) (by simpa using hv)
  have h₂ := Length.Arrival.row_size (Length.in_band τ.property)
    (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^v) le_rfl
  have hu := (div_le_iff₀ hcard).mp (h₂.trans
    (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ h.hc).mpr h₁)
      (mul_pos (by norm_num) slidingConstant_pos).le))
  rw [Contact.unit,Contact.window,Finset.card_product,Nat.cast_mul,inv_mul_le_iff₀ (by positivity),
    Finset.sum_product]
  have hr (a : Site) (ha : a ∈ box (2^v)) :
      (∑ b ∈ box (2^v), (g τ v + twoPoint ν (b-a))) ≤
        (box (2^v)).card * g τ v + 4 * slidingConstant * (h.c⁻¹ * g τ v) * (box (2^v)).card := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl ((row τ v a ha).trans hu)
  refine (Finset.sum_le_card_nsmul _ _ _ hr).trans_eq ?_
  rw [nsmul_eq_mul,cost]
  change _ = _ * g τ v * _
  ring

theorem average (h : Bounds) (hv : (2:ℝ)^v * Thermal.m τ ≤ 1) (hN : 2^v ≤ N)
    (hC : 0 ≤ C) {X : Reading ↥(box N)} (hX : Measurable X)
    (he : ∀ a b : ↥(box N), (∫⁻ t, X (t 0) ∂Marked.law G 1 a b) ≤
      ENNReal.ofReal (C * (g τ v + twoPoint ν (b.val-a.val)))) :
    Delay.whole τ v N X ≤ ENNReal.ofReal (C * cost h) := by
  have hu := (unit_pos τ v).le
  rw [Delay.whole,final_law G hX]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (paid τ h hv) hC))
  rw [mul_left_comm C,ENNReal.ofReal_mul hu]
  apply mul_le_mul_right
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg,window_sum hN]
  · rw [ends,sum_weight]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [sum_weight]
    exact Finset.sum_le_sum fun b _ => he a b
  intro e _
  have ha := Length.Return.Active.band τ
  exact mul_nonneg hC (add_nonneg (ha.axial_nonneg _) (ha.twoPoint_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
