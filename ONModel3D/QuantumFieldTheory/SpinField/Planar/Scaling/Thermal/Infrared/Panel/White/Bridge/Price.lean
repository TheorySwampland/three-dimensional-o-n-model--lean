module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Gap
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformly separated endpoints. Their susceptibility units cancel
the volume of the ordered pairs before taking the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open scoped Topology

local notation "Ω" => SpinConfiguration 2

namespace Bridge

open Finset

variable {N H X M α C : ℝ} {r R : ℕ}

private theorem scale (hn : 1 ≤ N) (hh : 1000*N ≤ H) (hX : 0 < X)
    (hM : 0 ≤ M) (hm : M ≤ H) (hr : 0 < (r:ℝ)) :
    let W := H*X/(r:ℝ)^3
    16*((M/X)^2*2*(125*r^3*(125*r^3*(2*(W^2/H^6))))) ≤ (N⁻¹)^2 := by
  intro W
  have hH : 0 < H := by linarith
  have hn' : 0 < N := by linarith
  apply le_trans (b := 16*((H/X)^2*2*(125*(r:ℝ)^3*(125*r^3*(2*(W^2/H^6))))))
  · have hw : 0 ≤ W := by unfold W; positivity
    gcongr
  rw [show 16*((H/X)^2*2*(125*(r:ℝ)^3*(125*r^3*(2*(W^2/H^6))))) =
    ((1000:ℝ)/H)^2 by unfold W; field_simp; ring]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [← one_div,div_le_div_iff₀ hH hn',one_mul]; exact hh) _

private theorem count {V : Finset Site} (hr : 1 ≤ r) (hv : V ⊆ Ramp.ball 0 r 2) :
    (Fintype.card ↥V : ℝ) ≤ 125 * (r:ℝ)^3 := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hv)
  rw [Ramp.ball,move,card_map,show (2:ℝ)*r = ↑(2*r:ℕ) by push_cast; rfl,
    Nat.floor_natCast] at hh
  rw [Fintype.card_coe]
  have h := Stiffness.Compact.box_card_le 2 hr
  norm_num at h
  exact hh.trans h

theorem price {L V : Finset Site} {b : Site → Site → ℝ} (hn : 1 ≤ N)
    (hh : 1000*N ≤ H) (hX : 0 < X) (hM : 0 ≤ M) (hm : M ≤ H)
    (hr : 1 ≤ r) (hl : L ⊆ Ramp.ball 0 r 2) (hv : V ⊆ Ramp.ball 0 r 2)
    (hb : ∀ x ∈ L, ∀ y ∈ V, b x y ≤ H*X/(r:ℝ)^3/H^8) :
    let W := H*X/(r:ℝ)^3
    16*((M/X)^2 * 2 * ∑ x : ↥L, ∑ y : ↥V,
      (H*W*b x.val y.val + W^2/H^6)) ≤ (N⁻¹)^2 := by
  intro W
  have hT : 1 ≤ H := by linarith
  have hH : 0 < H := zero_lt_one.trans_le hT
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hw : 0 < W := by unfold W; positivity
  refine le_trans ?_ (scale hn hh hX hM hm hr')
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by norm_num)
  have aux (Z : Finset Site) (hz : Z ⊆ Ramp.ball 0 r 2) (f : ↥Z → ℝ)
      {p : ℝ} (hp : 0 ≤ p) (hf : ∀ z, f z ≤ p) :
      ∑ z, f z ≤ 125 * (r:ℝ)^3 * p := by
    refine (sum_le_sum (fun z _ => hf z)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count hr hz) hp
  apply aux L hl _ (by positivity)
  intro x
  apply aux V hv _ (by positivity)
  intro y
  have hx : H*W*b x.val y.val ≤ W^2/H^6 := calc
    _ ≤ H*W*(W/H^8) := mul_le_mul_of_nonneg_left (hb _ x.property _ y.property)
      (by positivity)
    _ = W^2/H^7 := by field_simp
    _ ≤ W^2/H^6 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_right₀ hT (by decide))
  linarith only [hx]


variable {μ : ProbabilityMeasure Ω}

/-- The two roots need only be separated by the small
radius. No decay at larger multiples is used. -/
theorem missed (h : Power.Row μ α C r)
    (hr : 1 ≤ R) (hR : R ≤ r) (hv : (r:ℝ) ≤ H*R)
    (hC : 2*C ≤ H) {x y : Site} (hd : 2*(R:ℝ)+1 < dist x y) :
    2/H^11 * twoPoint μ (y-x) ≤ H*boxSum μ r/(r:ℝ)^3/H^8 := by
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hr₁ : 0 < (r:ℝ) := hr'.trans_le (Nat.cast_le.mpr hR)
  have hH : 0 < H := by linarith [h.constant]
  have hy : y-x ∉ box R := by
    rw [Critical.mem_box_norm,← dist_eq_norm,dist_comm]
    linarith only [hr',hd]
  obtain ⟨k,hk⟩ : ∃ k, R < ((y-x) k).natAbs := by
    by_contra! hh
    exact hy (Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr (by specialize hh k; omega))
  have ha := (h.free.regular.le_axial (y-x) k).trans (h.free.regular.axial_antitone hk.le)
  have hu : twoPoint μ (y-x) ≤ C * (boxSum μ R / (R:ℝ)^3) :=
    ha.trans (h.density R hr hR).1
  have hb : boxSum μ R ≤ boxSum μ r := by
    refine sum_le_sum_of_subset_of_nonneg (Critical.Cut.box_subset hR) ?_
    exact fun i _ _ => h.free.twoPoint_nonneg _
  have hp := h.free.boxSum_pos R
  have hp' := h.free.boxSum_pos r
  have hh : boxSum μ R / (R:ℝ)^3 ≤ H^3 * (boxSum μ r / (r:ℝ)^3) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul hb (pow_le_pow_left₀ hr₁.le hv 3)
      (by positivity) hp'.le).trans_eq (by ring)
  have hq : twoPoint μ (y-x) ≤ H/2 * (H^3 * (boxSum μ r / (r:ℝ)^3)) :=
    hu.trans (mul_le_mul (by linarith only [hC]) hh (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2/H^11)).trans_eq ?_
  field_simp

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
