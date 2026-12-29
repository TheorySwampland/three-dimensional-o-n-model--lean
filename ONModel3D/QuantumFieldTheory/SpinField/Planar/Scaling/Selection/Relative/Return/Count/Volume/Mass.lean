module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Volume.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Decay

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the fixed-height avoidance estimate over the occupied
heights of two finite sets on opposite sides of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial axial_pos)
open Equator.Arm.Opening.Guard
open Equator.Window.Bridge (miss)

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

private theorem height_count {U : Finset Site} {o : Site} {r : ℕ}
    (hU : U ⊆ move o (box r)) : (U.image (fun x => x 0)).card ≤ 2*r+1 := by
  refine (card_le_card (t := Finset.Icc (o 0-(r:ℤ)) (o 0+(r:ℤ))) ?_).trans ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hc := (box_mem_iff _ _).mp (Hole.mem_cube.mp (hU hx)) 0
    change -(r:ℤ) ≤ x 0-o 0 ∧ x 0-o 0 ≤ r at hc
    rw [mem_Icc]
    omega
  · rw [Int.card_Icc]
    omega

theorem volume_mass (hν : IsFreeBoundaryState betaChi ν) :
    ∃ κ > (0:ℝ), ∃ K > (0:ℝ), ∀ r s h : ℕ, 1 ≤ s → s ≤ r → 1 ≤ h →
      ∀ {U V : Finset Site} {o p : Site},
        U ⊆ move o (box r) → V ⊆ move o (box r) →
        (∀ x ∈ U, 0 < x 0) → (∀ y ∈ V, y 0 < 0) →
        (∀ x ∈ U, ∀ y ∈ V, (s:ℝ) ≤ ‖y-x‖) →
        ∀ᶠ M : ℕ in atTop, ∀ᶠ Λ : Finset Site in atTop,
          (∑ x ∈ U, ∑ y ∈ V, twoPoint ν (y-x) * miss ν (record p h (box M)) x y Λ) ≤
            K*(r:ℝ)^6*axial ν s*((h:ℝ)/s)^(2+κ) := by
  obtain ⟨C,hC,κ,hκ,hdecay⟩ := decay hν
  let K := 4050*C*(2:ℝ)^κ
  refine ⟨κ,hκ,K,by unfold K; positivity,?_⟩
  intro r s h hs hsr hh U V o p hU hV hu hv hsep
  let I := U.image (fun x => x 0)
  let J := V.image (fun y => y 0)
  let P (z : ℤ) := U.filter (fun x => x 0 = z)
  let Q (w : ℤ) := V.filter (fun y => y 0 = w)
  let D := (4*(r:ℝ)+1)^2*((2*(h:ℝ)+1)^2*(C*((↑(2*h:ℕ):ℝ)/s)^κ*axial ν s))
  have hD : 0 < D := by
    have := axial_pos hν s
    unfold D
    positivity
  have hlocal : ∀ᶠ M : ℕ in atTop, ∀ z ∈ I, ∀ w ∈ J, ∀ᶠ Λ : Finset Site in atTop,
      (∑ x ∈ P z, ∑ y ∈ Q w, twoPoint ν (y-x) * miss ν (record p h (box M)) x y Λ) ≤ 2*D := by
    simp only [eventually_all_finset]
    intro z hz w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    have hd := separated_fixed (p := p) (U := P (x 0)) (V := Q (y 0)) hν hC hκ hdecay
      (hu x hx) (neg_pos.mpr (hv y hy))
      (fun _ ha => hU (mem_filter.mp ha).1) (fun _ ha => hV (mem_filter.mp ha).1)
      (fun _ ha => (mem_filter.mp ha).2) (fun _ ha => by simpa using (mem_filter.mp ha).2)
      hs hh (fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) hD
    filter_upwards [hd] with M hM
    filter_upwards [hM] with Λ hΛ
    push_cast at hΛ
    exact hΛ.trans_eq (by unfold D; push_cast; ring)
  have hUC : (I.card:ℝ) ≤ 2*(r:ℝ)+1 := by exact_mod_cast height_count hU
  have hVC : (J.card:ℝ) ≤ 2*(r:ℝ)+1 := by exact_mod_cast height_count hV
  have hr : (1:ℝ) ≤ r := Nat.one_le_cast.mpr (hs.trans hsr)
  have hh' : (1:ℝ) ≤ h := Nat.one_le_cast.mpr hh
  let T := (h:ℝ)/s
  have hT : 0 < T := by unfold T; positivity
  have hHT : (h:ℝ) ≤ (r:ℝ)*T := by
    calc
      _ = (s:ℝ)*T := by unfold T; field_simp [show (s:ℝ) ≠ 0 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsr) hT.le
  have hH : (2*(h:ℝ)+1)^2 ≤ 9*(r:ℝ)^2*T^2 := by
    calc
      _ ≤ (3*((r:ℝ)*T))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hh',hHT]) _
      _ = _ := by ring
  have hR : (4*(r:ℝ)+1)^2 ≤ 25*(r:ℝ)^2 := by
    calc
      _ ≤ (5*(r:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hr]) _
      _ = _ := by ring
  have hscale : ((↑(2*h:ℕ):ℝ)/s)^κ = (2:ℝ)^κ*T^κ := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hT.le]
    congr 1
    simp only [T,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have hcost : (I.card:ℝ)*(J.card:ℝ)*(2*D) ≤ K*(r:ℝ)^6*axial ν s*T^(2+κ) := by
    calc
      _ ≤ (3*(r:ℝ))*(3*(r:ℝ))*(2*D) := by
        have h := show 2*(r:ℝ)+1 ≤ 3*(r:ℝ) by linarith only [hr]
        gcongr
        · exact hUC.trans h
        · exact hVC.trans h
      _ ≤ (3*(r:ℝ))*(3*(r:ℝ))*
          (2*(25*(r:ℝ)^2*(9*(r:ℝ)^2*T^2*(C*((↑(2*h:ℕ):ℝ)/s)^κ*axial ν s)))) := by
        have := axial_pos hν s
        unfold D
        gcongr
      _ = _ := by rw [hscale,Real.rpow_add hT,Real.rpow_two]; unfold K; ring
  filter_upwards [hlocal] with M hM
  have hMV : ∀ᶠ Λ : Finset Site in atTop, ∀ z ∈ I, ∀ w ∈ J,
      (∑ x ∈ P z, ∑ y ∈ Q w, twoPoint ν (y-x) * miss ν (record p h (box M)) x y Λ) ≤ 2*D := by
    simpa only [eventually_all_finset] using hM
  filter_upwards [hMV] with Λ hΛ
  let F (x y : Site) := twoPoint ν (y-x) * miss ν (record p h (box M)) x y Λ
  have hUm : ∀ x ∈ U, x 0 ∈ I := fun x hx => mem_image.mpr ⟨x,hx,rfl⟩
  have hVm : ∀ y ∈ V, y 0 ∈ J := fun y hy => mem_image.mpr ⟨y,hy,rfl⟩
  calc
    (∑ x ∈ U, ∑ y ∈ V, F x y) = ∑ z ∈ I, ∑ w ∈ J, ∑ x ∈ P z, ∑ y ∈ Q w, F x y := by
      rw [← sum_fiberwise_of_maps_to hUm]
      refine sum_congr rfl fun z _ => ?_
      have hf (x : Site) : (∑ y ∈ V, F x y) = ∑ w ∈ J, ∑ y ∈ Q w, F x y :=
        (sum_fiberwise_of_maps_to hVm (F x)).symm
      simp_rw [hf]
      exact sum_comm
    _ ≤ ∑ z ∈ I, ∑ w ∈ J, 2*D := sum_le_sum fun z hz => sum_le_sum fun w hw => hΛ z hz w hw
    _ = (I.card:ℝ)*(J.card:ℝ)*(2*D) := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
