module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! The square of the cost of one pair is summable over the two
labels, with a constant common to the temperature band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi twoPoint boxSum)
open Length.Weak (level level_sq level_pos)
open Finset

variable {β C H : ℝ} {r : ℕ}

theorem row_square : ∃ D > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r : ℕ, 1 ≤ r →
    (2*r:ℝ) * m β ≤ 1 → ∀ x ∈ box r,
      (∑ y ∈ box r, twoPoint (freeState β) (x-y) ^ 2) ≤
        D * (box r).card * (level β r ^ 2)^2 := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨D,hD,hs⟩ := Infrared.White.bubble_le hη (inv_pos.mpr hc)
  let L := (slidingConstant * (2:ℝ)^2)^2
  have hL : 0 < L := by have := slidingConstant_pos; unfold L; positivity
  refine ⟨D*L,by positivity,fun β hβ r hr hm x hx => ?_⟩
  have ha := Length.Return.Active.of_mem (Length.in_band hβ)
  have h₂ : (↑(2*r:ℕ):ℝ) * m β ≤ 1 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hm
  have hb := hs ha (2*r) (by omega) (hg.history hc hβ h₂)
  have hv := Length.Ratio.Window.box_multiple ha hr (by decide : 0 < 2)
  have hv' := pow_le_pow_left₀ (Length.positive (Length.in_band hβ) _).le hv 2
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have ht : (r:ℝ)^3 ≤ ((2*r:ℕ):ℝ)^3 := by
    gcongr
    omega
  have hcard : (r:ℝ)^3 ≤ (box r).card := by exact_mod_cast cube_le_card_box r
  calc
    _ ≤ ∑ y ∈ box (2*r), twoPoint (freeState β) y ^ 2 := by
      refine sum_le_sum_of_injOn (fun y => x-y) (fun _ _ _ _ he => sub_right_inj.mp he) ?_
        (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact sub_mem_double_box hx hy
    _ ≤ D * ((slidingConstant * (2:ℝ)^2 * boxSum (freeState β) r)^2 / (r:ℝ)^3) := by
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
      refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ht).trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa only [Nat.cast_ofNat] using! hv'
    _ = D * L * (r:ℝ)^3 * (level β r ^ 2)^2 := by
      rw [level_sq (Length.in_band hβ)]
      unfold L Length.X
      change _ = _ * (boxSum (freeState β) r / _) ^ 2
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity))
      (sq_nonneg _)

theorem cost_square : ∃ D > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r : ℕ, 2 ≤ r →
    (2*r:ℝ) * m β ≤ 1 →
      (∑ x : ↥(box r), ∑ y : ↥(box r), pairCost β r x.val y.val ^ 2) ≤
        D * ((box r).card * level β r ^ 2)^2 := by
  obtain ⟨C,hC,hb⟩ := row_square
  obtain ⟨H,hH,ha⟩ := Infrared.Endpoint.arm_level Current.bounded_twist
  refine ⟨2*C+8*H^4,by positivity,fun β hβ r hr hm => ?_⟩
  have hβ' := Length.in_band hβ
  have hs : reach β r ≤ H * level β r := ha β hβ' r hr
  have hu := pow_le_pow_left₀ (reach_nonneg hβ'.1.le r) hs 4
  have hh (x y : Site) :
      pairCost β r x y ^ 2 ≤ 2 * twoPoint (freeState β) (x-y) ^ 2 +
        8 * (H * level β r)^4 := by
    unfold pairCost
    nlinarith only [hu,sq_nonneg (twoPoint (freeState β) (x-y) - 2 * reach β r ^ 2)]
  have hrow (x : ↥(box r)) :
      (∑ y : ↥(box r), pairCost β r x.val y.val ^ 2) ≤
        (2*C+8*H^4) * (box r).card * (level β r ^ 2)^2 := by
    refine (sum_le_sum fun y _ => hh x.val y.val).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    have hy := hb β hβ r (by omega) hm x.val x.property
    rw [← Finset.sum_coe_sort] at hy
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hy zero_le_two) _).trans_eq (by ring)
  refine (sum_le_sum fun x _ => hrow x).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
