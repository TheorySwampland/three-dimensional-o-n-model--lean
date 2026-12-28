module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Interior

/-! Uniform Wick cost for a centered, unnormalized trace in a small
ball. Each crossing edge absorbs its own inversion factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open Stress.Insertion
open Stress.Insertion.Radial hiding step
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain traceAt pairAt vacuum shift)
open Stress.Fixed.Shell.Plane (radius_sub)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ e a : ℝ} {u v : Config 2 2}

def chord (Δ : ℝ) (u : Config 2 2) := radius (u 0 - u 1)^(-2*Δ)

def charge (K : Kernel 2) (Δ : ℝ) (u : Config 2 2) :=
  (1/2:ℝ) • plain K Δ u - chord Δ u • vacuum K Δ

theorem chord_pos (Δ : ℝ) (hu : Good u) : 0 < chord Δ u :=
  Real.rpow_pos_of_pos (radius_pos (sub_ne_zero.mpr (hu.1.ne (by decide)))) _

theorem charge_eq (K : Kernel 2) (Δ : ℝ) (hu : Good u) :
    charge K Δ u = chord Δ u • pairAt K Δ (u 0) (u 1) := by
  have hz : (![(u 0),(u 1)] : Config 2 2) = u := by funext i; fin_cases i <;> rfl
  have hp := radius_pos (sub_ne_zero.mpr (hu.1.ne (by decide : (0:Fin 2) ≠ 1)))
  rw [charge,plain,pairAt,traceAt,Fin.sum_univ_two,hz,smul_sub,smul_smul,chord,
    neg_mul,Real.rpow_neg hp.le,← mul_div_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne']

theorem remote (hu : Small u) (i j : Fin 2) :
    1/2 ≤ radius (u i) * radius (inversion (u i) - u j) := by
  have hp := radius_pos (hu.good.2.1 i)
  have hh := mul_le_mul_of_nonneg_left (radius_sub (inversion (u i)) (u j)) hp.le
  rw [inv_radius (hu.good.2.1 i),mul_inv_cancel₀ hp.ne',mul_add] at hh
  have hc := mul_le_mul (hu.size i) (hu.size j) (radius_pos (hu.good.2.1 j)).le (by norm_num)
  linarith only [hc,hh]

theorem edge_cap (hl : 0 ≤ Δ) (hr : Δ ≤ 1) (hu : Small u) (i j : Fin 2) :
    (radius (u i)^(2*Δ))⁻¹ * radius (inversion (u i) - u j)^(-2*Δ) ≤ 4 := by
  have hp := radius_pos (hu.good.2.1 i)
  have he := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) (remote hu i j)
    (show -(2*Δ) ≤ 0 by linarith only [hl])
  have hv : 0 ≤ radius (inversion (u i) - u j) := Real.sqrt_nonneg _
  rw [Real.mul_rpow hp.le hv,Real.rpow_neg hp.le] at he
  rw [neg_mul]
  refine he.trans ?_
  rw [one_div,Real.inv_rpow zero_le_two,Real.rpow_neg zero_le_two,inv_inv]
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
    (show 2*Δ ≤ (2:ℝ) by linarith only [hr])).trans_eq (by norm_num)

theorem bridge_cap (hl : 0 ≤ Δ) (hr : Δ ≤ 1) (hu : Small u) (i : Fin 2) :
    Pair.bridge Δ ![i,i] ![i,i] u u ≤ 32 := by
  let r (i : Fin 2) := (radius (u i)^(2*Δ))⁻¹
  let f (i j : Fin 2) := radius (inversion (u i) - u j)^(-2*Δ)
  have hb (i j : Fin 2) : r i * f i j ≤ 4 := edge_cap hl hr hu i j
  have hn (i j : Fin 2) : 0 ≤ r i * f i j := mul_nonneg
    (inv_nonneg.mpr (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have ht := add_le_add
    (mul_le_mul (hb 0 0) (hb 1 1) (hn 1 1) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul (hb 0 1) (hb 1 0) (hn 1 0) (by norm_num : (0:ℝ) ≤ 4))
  norm_num at ht
  simp only [Pair.bridge,Pair.prefactor,Fin.prod_univ_two,Pair.edge,Matrix.cons_val_zero,
    Matrix.cons_val_one,ite_true,Collision.powerKernel,interaction_radius,mul_inv]
  exact le_trans (le_of_eq (by unfold r f; ring)) ht

def single (K : Kernel 2) (Δ : ℝ) (u : Config 2 2) (i : Fin 2) :=
  state (magneticExtension K) Δ ![i,i] u

variable (h : Dose.Leg.Geometry K Δ)
include h

theorem single_mean (hu : Good u) (i : Fin 2) :
    ⟪single K Δ u i,vacuum K Δ⟫_ℝ = chord Δ u := by
  rw [real_inner_comm,single,Pair.inside h _ hu]
  simp only [Pair.edge,Matrix.cons_val_zero,Matrix.cons_val_one,ite_true]
  rfl

theorem remove_bound (h₀ : Pair.UnitVacuum K Δ) (hs : Sphere.Separated K Δ)
    (hl : 0 ≤ Δ) (hr : Δ ≤ 1) (hu : Small u) (i : Fin 2) :
    ‖Pair.remove (single K Δ u i)‖ ≤ 6 := by
  have hh := Pair.wick h ![i,i] ![i,i] hs hu.good hu.good
  have hm := Pair.flow_norm h h₀ unit_one (single K Δ u i)
  rw [one_mul,flow_one h.conformal h.bounded,flow_one h.conformal h.bounded] at hm
  refine le_of_sq_le_sq ?_ (by norm_num : (0:ℝ) ≤ 6)
  rw [hm,single]
  linarith only [hh,bridge_cap hl hr hu i]

theorem charge_bound (h₀ : Pair.UnitVacuum K Δ) (hs : Sphere.Separated K Δ)
    (hl : 0 ≤ Δ) (hr : Δ ≤ 1) (hu : Small u) :
    ‖charge K Δ u‖ ≤ 6 := by
  have he : charge K Δ u = (1/2:ℝ) •
      (Pair.remove (single K Δ u 0) + Pair.remove (single K Δ u 1)) := by
    rw [Pair.remove,Pair.remove,single_mean h hu.good,single_mean h hu.good]
    unfold charge single plain
    module
  have hb := remove_bound h h₀ hs hl hr hu
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  linarith only [hb 0,hb 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
