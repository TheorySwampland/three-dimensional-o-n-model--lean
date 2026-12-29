module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Double.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Linarith

/-! The heated row controls charge two at every radius in its mass
window. Short radii use the common first-step lower bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude)
open Thermal.Length Thermal.Length.Weak
open Equator.Window.Ramp.Budget.Trial.Wired.Double (diagonal diagonal_le_one)
open Thermal.Ring.Patch (oneRoot)
open Critical (mem_box_norm)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Length.Arrival (four)

theorem radius_bound (ht : Current.BoundedTwist) {L : ℕ} (hL : 1 ≤ L) :
    ∃ A > (0:ℝ), ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → s ≤ d → (d:ℝ)*m β ≤ 1 →
      Weak.quotient β d ≤ scaleCost L * Weak.quotient β s → (d:ℝ)/s ≤ A := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth ht
  have hsf := scaleCost_pos hL
  refine ⟨(scaleCost L / c)^2, by positivity, ?_⟩
  intro β s d hs hd hm hq
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (hs.trans hd)
  have hr := div_pos hd' hs'
  have h1 : (1:ℝ) ≤ d / (s:ℝ) := (one_le_div hs').mpr (Nat.cast_le.mpr hd)
  have hX : 0 < X β s := positive (in_band β.property) s
  have h₁ := (hg β β.property s d hs hd hm).1
  have h₂ : c * Real.sqrt ((d:ℝ)/s) ≤ scaleCost L := by
    apply le_of_mul_le_mul_right _ hX
    apply le_of_mul_le_mul_right _ hr
    calc
      _ = c * (((d:ℝ)/s)^((1:ℝ)/2) * ((d:ℝ)/s)^((1:ℝ))) * X β s := by
        rw [Real.sqrt_eq_rpow, Real.rpow_one]
        ring
      _ ≤ X β d := by
        rw [← Real.rpow_add hr]
        refine le_trans ?_ h₁
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hc.le) hX.le
      _ ≤ scaleCost L * X β s * ((d:ℝ)/s) := by
        rw [Weak.quotient,Weak.quotient,div_le_iff₀ hd'] at hq
        exact hq.trans_eq (by ring)
  refine (Real.sq_sqrt hr.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)
  exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le h₂)

theorem remote (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 0 < H ∧ ∀ (β : Length.Band) (d : ℕ), 1 ≤ d → (d:ℝ)*m β ≤ 1 →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (x : ↥(box N)),
      (∀ y ∈ S, (d:ℝ) / 2 ≤ ‖y.val - x.val‖) →
      diagonal (freeGraph (in_band β.property).1.le (box N)) S x ≤ H * amplitude (XY.freeState β) d := by
  obtain ⟨α,C,_,_,hC,hrow⟩ := Power.rows_of_current ht
  obtain ⟨K,hK,B,hB,hp⟩ := peak (α := α) hC ht
  let L := 16 * K
  have hL : 1 ≤ L := by unfold L; omega
  obtain ⟨A,hA,hr⟩ := radius_bound ht hL
  let W := max (L:ℝ) A
  let b := Critical.Drop.axial (XY.freeState (betaChi/2)) 1 ^ 2
  have hb : 0 < b := pow_pos (free_axial_pos (half_pos betaChi_pos) _) _
  let U := max B b⁻¹
  have hU : 0 < U := lt_max_of_lt_left hB
  have hW : 0 < W := lt_max_of_lt_right hA
  have hc := zero_lt_one.trans_le hC
  refine ⟨U*(C*W^2),by positivity,fun β d hd hm N S x hx => ?_⟩
  have h := hrow β β.property d hm
  rw [mul_assoc]
  have low (hle : (d:ℝ)/↑(1:ℕ) ≤ W) :
      diagonal (freeGraph (in_band β.property).1.le (box N)) S x ≤ U * (C * W^2 * amplitude (XY.freeState β) d) := by
    refine (diagonal_le_one ..).trans ?_
    rw [← inv_mul_cancel₀ hb.ne']
    exact mul_le_mul (le_max_right _ _)
      ((Ratio.floor β.property (le_refl 1)).trans (comparable β h le_rfl hd hle)) hb.le hU.le
  by_cases hge : L ≤ d
  · obtain ⟨i,hpeak,hi,hq⟩ := Weak.pick (in_band β.property) hL hge
    have hsi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
    have his := (Nat.le_mul_of_pos_left _ hL).trans hi
    have hle := (hr β (2^i) d hsi his hm hq).trans (le_max_right (L:ℝ) A)
    cases i with
    | zero => rw [pow_zero] at hle; exact low hle
    | succ j =>
      have hm' := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr his)
        (Thermal.m_nonneg (in_band β.property))).trans hm
      refine (hp β j hpeak (hrow β β.property _ hm') N S x ?_).trans (mul_le_mul (le_max_left _ _)
        (comparable β h hsi his hle) (h.free.amplitude_pos _).le hU.le)
      intro y hy
      refine le_trans ?_ (hx y hy)
      rw [le_div_iff₀ zero_lt_two]
      exact_mod_cast (show K * (8*2^(j+1)) * 2 ≤ d from
        (show K * (8*2^(j+1)) * 2 = L*2^(j+1) by unfold L; ring).trans_le hi)
  apply low
  rw [Nat.cast_one,div_one]
  exact (Nat.cast_le.mpr (le_of_not_ge hge)).trans (le_max_left _ _)

theorem all_volumes (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Length.Band) (d : ℕ), 1 ≤ d → (d:ℝ)*m β ≤ 1 →
      ∀ N : ℕ, ∀ x : ↥(box N), x.val ∈ box (d/8) →
      four (Wired.graph β d N)
        none none (some x) (some x) 1 ≤ K * amplitude (XY.freeState β) d := by
  obtain ⟨K,hK,hc⟩ := remote ht
  refine ⟨K,hK,fun β d hd hm N x hx => ?_⟩
  have hsmall : ‖x.val‖ ≤ (d:ℝ)/2 := by
    refine (mem_box_norm.mp hx).trans ?_
    rw [le_div_iff₀ zero_lt_two]
    exact_mod_cast (show d/8*2 ≤ d by omega)
  have hfar (y : ↥(box N)) (hy : y ∈ outside (d+1) N) : (d:ℝ)/2 ≤ ‖y.val - x.val‖ := by
    have hy' : (d:ℝ) < ‖y.val‖ :=
      lt_of_not_ge fun hg => outside_iff.mp hy (mem_box_norm.mpr hg)
    have hn := norm_sub_le_norm_sub_add_norm_sub y.val x.val 0
    rw [sub_zero,sub_zero] at hn
    linarith
  have hx' : x ∉ outside (d+1) N := fun hy =>
    outside_iff.mp hy (Critical.Cut.box_subset (by omega : d/8 ≤ d) hx)
  have he := hc β d hd hm N (outside (d+1) N) x hfar
  rw [diagonal,oneRoot,ite_eq_right hx'] at he
  exact he

theorem uniform (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Length.Band) (d : ℕ), 1 ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
      ∀ x : ↥(box N), x.val ∈ box (d/8) →
        four (Wired.graph β d N)
          none none (some x) (some x) 1 ≤ K * amplitude (XY.freeState β) d := by
  obtain ⟨K,hK,hb⟩ := all_volumes ht
  exact ⟨K,hK,fun β d hd hm => Eventually.of_forall (hb β d hd hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Double
end
