module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch.Plane
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hölder's inequality on the actual pairs of report sites retains a
positive power of the relative volume of the smaller table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch

open Finset StatisticalMechanics Real
open Equator.Window.Bridge Equator.Window.Bridge.Overlap
open Equator.Arm.Opening.Guard (Flat)

variable {ν δ : ℝ} {r : ℕ} {J U V : Finset Site} {c : Site}

def thinPower (ν : ℝ) := (conjExponent (exponent ν))⁻¹

theorem thinPower_pos (hl : 1/2 ≤ ν) (hu : ν < 3/4) : 0 < thinPower ν :=
  (HolderConjugate.conjExponent (exponent_gt hl hu)).symm.inv_pos

def thinCost (ν : ℝ) := planeCost ν ^ (exponent ν)⁻¹ * (8000:ℝ) ^ thinPower ν

theorem thinCost_pos (hl : 1/2 ≤ ν) (hu : ν < 3/4) : 0 < thinCost ν :=
  mul_pos (rpow_pos_of_pos (planeCost_pos hl hu) _) (rpow_pos_of_pos (by norm_num) _)

theorem kernel_thin (hr : 1 ≤ r) (hl : 1/2 ≤ ν) (hu : ν < 3/4)
    (hJ : Flat J) (hU : U ⊆ move c (box (7*r))) (hV : V ⊆ move c (box (7*r)))
    (hδ : 0 ≤ δ) (hv : (V.card:ℝ) ≤ δ*(r:ℝ)^3) :
    ∑ x ∈ U, ∑ y ∈ V, kernel ν r J x y ≤ thinCost ν * δ ^ thinPower ν * (r:ℝ)^6 := by
  let p := exponent ν
  let q := conjExponent p
  let F (z : Site × Site) := kernel ν r J z.1 z.2
  let W := move c (box (7*r))
  let R := (r:ℝ)^6
  have hpq : p.HolderConjugate q := HolderConjugate.conjExponent (exponent_gt hl hu)
  have hF (z : Site × Site) : 0 ≤ F z := kernel_nonneg ..
  have hS : (∑ z ∈ U ×ˢ V, F z ^ p) ≤ planeCost ν * R :=
    (sum_le_sum_of_subset_of_nonneg (product_subset_product hU hV)
      (fun z _ _ => rpow_nonneg (hF z) _)).trans (by
        rw [Finset.sum_product]
        exact kernel_sum_flat hr hl hu hJ (Subset.refl W))
  have hC : ((U ×ˢ V).card:ℝ) ≤ (8000*δ)*R := by
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul (total_bound hr hU) hv (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by unfold R; ring)
  have hh := inner_le_Lp_mul_Lq_of_nonneg (s := U ×ˢ V) (f := F)
    (g := fun _ => (1:ℝ)) hpq (fun z _ => hF z) (fun _ _ => zero_le_one)
  simp only [mul_one,Real.one_rpow,sum_const,nsmul_eq_mul,one_div] at hh
  have hR : 0 < R := by unfold R; positivity
  have hpow : R ^ p⁻¹ * R ^ q⁻¹ = R := by
    rw [← rpow_add hR,hpq.inv_add_inv_eq_one,rpow_one]
  calc
    _ = ∑ z ∈ U ×ˢ V, F z := by rw [Finset.sum_product]
    _ ≤ (planeCost ν * R) ^ p⁻¹ * ((8000*δ)*R) ^ q⁻¹ :=
      hh.trans (mul_le_mul (rpow_le_rpow (sum_nonneg fun z _ => rpow_nonneg (hF z) _)
        hS hpq.inv_nonneg) (rpow_le_rpow (Nat.cast_nonneg _) hC hpq.symm.inv_nonneg)
        (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (by have := planeCost_pos hl hu; positivity) _))
    _ = thinCost ν * δ ^ thinPower ν * (R ^ p⁻¹ * R ^ q⁻¹) := by
      rw [mul_rpow (planeCost_pos hl hu).le hR.le,mul_rpow (by positivity : 0 ≤ 8000*δ) hR.le,
        mul_rpow (by norm_num : (0:ℝ) ≤ 8000) hδ]
      unfold thinCost thinPower
      ring
    _ = _ := by rw [hpow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
end
