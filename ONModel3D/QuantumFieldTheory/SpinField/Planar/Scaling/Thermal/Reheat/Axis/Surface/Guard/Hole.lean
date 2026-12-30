module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two panels depend on the finite volume. Take the limit in
the avoidance count before specifying the panels. The constants depend
only on the separation, precision and target error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (boxSum twoPoint betaChi)
open NonGaussian.Threshold (betaChi_pos)
open UniqueCFT.Entropy (cmi)
open Equator.Window.Ramp (Panel truth)
open Equator.Window.Bridge (cmi_excess)
open Equator.Arm.Opening.Guard.Hole (upper lower sides size balance far far_nonneg mem_cube)

variable {η c₁ C₁ : ℝ}

theorem unit (htw : Current.BoundedTwist) (hg : Growth η c₁ C₁) (hη : 0 < η)
    (hc₁ : 0 < c₁) : Across := by
  intro L c₀ ε hL hc₀ hε
  obtain ⟨D,C,γ,hD,ha⟩ := Detect.Window.Bridge.calibrated htw
  let b : Length.Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  obtain ⟨_,hp,_,_⟩ := ha b _ (Detect.Row.of_band b) 0 (by simp)
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hc' : c ≤ 1 := min_le_right _ _
  have hγ := sub_pos.mpr (Equator.Window.Bridge.Overlap.exponent_gt hp.lower hp.upper)
  obtain ⟨n,hn⟩ := exists_nat_ge (1 / (Equator.Window.Bridge.Overlap.exponent γ - 1))
  rw [div_le_iff₀ hγ] at hn
  let F := factor C γ D (2*L^2)
  have hF : 0 ≤ F := factor_nonneg hp.one
  let K := far c γ
  have hK : 0 ≤ K := far_nonneg hc γ
  let H := 1 + F * 125^2 * K / (ε/2)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have h₂ : F * 125^2 * (K/H) ≤ ε/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hH']
    have he : ε/2 * H = ε/2 + F * 125^2 * K := by
      unfold H
      rw [mul_add,mul_one,mul_div_cancel₀ _ (half_pos hε).ne']
    linarith only [he,hε]
  let A := F * 125^2 * H^(n+1)
  have hA : 0 ≤ A := by positivity
  let δ := ε / (4*(A+1))
  have hδ : 0 < δ := by positivity
  have h₁ : 2 * (A*δ) ≤ ε/2 := by
    have he : δ * (4*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  obtain ⟨N,hN,hl⟩ := leave hg hη hc₁ hδ
  refine ⟨δ,N,hδ,1/6,by norm_num,?_⟩
  filter_upwards [hl,eventually_ge_atTop 1] with r hleave hr β hβ X hx hX o J ho hJ hm
  let ν := XY.freeState β
  have hν := Detect.Row.of_band β
  let _ : Detect.Coupling (β:ℝ) := ⟨hν.pos,hν.le⟩
  obtain ⟨G,hG,hupp,he⟩ := ha β ν hν r (hβ.trans (by norm_num))
  have a : Calibration β ν D C γ G r := ⟨hν,hD,hG,fun t _ => hupp t,he⟩
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hcr : c * r ≤ c₀ * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr'.le
  have s := sides o r c
  have hu : ∀ x ∈ upper o r c, 1 ≤ x 0 ∧ x 0 ≤ r := by
    intro x hx
    have h := s.above x hx
    have h' : (0:ℝ) < x 0 := (mul_pos hc hr').trans_le h
    have hz := ((box_mem_iff _ _).mp (mem_cube.mp (s.left hx)) 0).2
    rw [Pi.sub_apply,ho,sub_zero] at hz
    exact ⟨by exact_mod_cast h',hz⟩
  have hv : ∀ y ∈ lower o r c, y 0 ≤ 0 := by
    intro y hy
    have h : (y 0 : ℝ) ≤ 0 := (s.below y hy).trans (neg_nonpos.mpr (mul_pos hc hr').le)
    exact_mod_cast h
  have hbox : Tendsto box atTop atTop := tendsto_atTop.2 fun A => eventually_subset_box A
  filter_upwards [hbox.eventually (total (J := J) hν (Nat.mul_le_mul_right r hN)
      s.left s.right hu hv (hleave β hβ)),
    eventually_subset_box J,eventually_subset_box (move o (box (20*r)))] with l ht hs hΛ
  intro Y Y' hY hY'
  have y₁ : Y.Fits (upper o r c) L := ⟨fun x hx => by
    obtain ⟨h,h'⟩ := mem_filter.mp (hY.1 hx)
    unfold upper
    exact mem_filter.mpr ⟨h,hcr.trans h'⟩,hY.2⟩
  have y₂ : Y'.Fits (lower o r c) L := ⟨fun x hx => by
    obtain ⟨h,h'⟩ := mem_filter.mp (hY'.1 hx)
    unfold lower
    exact mem_filter.mpr ⟨h,h'.trans (neg_le_neg hcr)⟩,hY'.2⟩
  have hd : Disjoint Y.support Y'.support :=
    ((s.apart hr hc).mono_left y₁.1).mono_right y₂.1
  change cmi (Equator.Window.Ramp.White.H (XY.freeLaw β (box l)) X) Y.read (truth J) Y'.read ≤ ε
  rw [cmi_excess _ _ (Equator.Window.Ramp.read_disjoint hd)]
  refine (information a hL hx hX s y₁ y₂ hr hc hc' hJ hs hΛ hH hn).trans ?_
  push_cast at ht
  exact balance hr hF hK hH hδ.le rfl h₁ h₂ hm (Nat.cast_nonneg _)
    (size s.left hr) (size s.right hr) (Nat.cast_nonneg _) (Critical.box_double_card_le hr) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole
