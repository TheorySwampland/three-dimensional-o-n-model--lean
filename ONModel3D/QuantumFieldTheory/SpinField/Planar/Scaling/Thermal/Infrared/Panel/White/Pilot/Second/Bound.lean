module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Second.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Peak
import Mathlib.Tactic.Positivity

/-! Compare each actual heated pair after the finite-volume update with
its full free-state counterpart. The constant covers all separations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open NonGaussian.Threshold (axial)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Ramp.Budget.Trial.Relay (offset offset_subset offset_diameter)
open Thermal.Length.Return (Active)
open Equator.Window
open Prediction (gap gap_le)
open scoped InnerProductSpace

variable {x y : Site} {l d : ℕ}

private theorem short (b : Length.Band) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hs : gap x y < 12) :
    Dose.pair μ x y ≤ (axial (XY.freeState (betaChi/2)) 36)⁻¹ * twoPoint (XY.freeState b) (y-x) := by
  have ha := half_pos betaChi_pos
  have hv : axial (XY.freeState b) 36 ≤ twoPoint (XY.freeState b) (y-x) :=
    (Active.band b).magnetic_order.axis_le ((NonGaussian.Charge.Cube.l1_le
      (NonGaussian.Charge.Tail.radius_le.mp (le_refl (gap x y)))).trans (by omega))
  have hu₀ := Threshold.free_twoPoint_mono ha.le b.property.1 (Pi.single 0 (36:ℤ))
  have h₂ : axial (XY.freeState (betaChi/2)) 36 ≤ twoPoint (XY.freeState b) (y-x) := by
    change axial (XY.freeState (betaChi/2)) 36 ≤ axial (XY.freeState b) 36 at hu₀
    exact hu₀.trans hv
  have hu : Dose.pair μ x y ≤ (1:ℝ) := by
    unfold Dose.pair
    have he : (∫ _ : SpinConfiguration 2, (1:ℝ) ∂μ.toMeasure) = 1 := by simp
    refine (integral_mono (integrable_spin_inner μ x y) (integrable_const _) ?_).trans_eq he
    intro σ
    exact (real_inner_le_norm _ _).trans_eq
      (by simp only [norm_eq_of_mem_sphere,mul_one])
  refine hu.trans ((le_inv_mul_iff₀ (free_axial_pos ha _)).mpr ?_)
  rw [mul_one]
  exact h₂

theorem update_pair (ht : Current.BoundedTwist) :
    ∃ K > (0:ℝ), ∀ (b : Length.Band) (o : Site) (l d : ℕ), 2*l ≤ d → (d:ℝ)*m b ≤ 1 →
      ∀ σ, ∀ x ∈ offset o l, ∀ y ∈ offset o l,
        Dose.pair (updateLaw b (move o (box d)) σ) x y ≤ K * twoPoint (XY.freeState b) (y-x) := by
  obtain ⟨A,hA,ha⟩ := arm_radius ht
  obtain ⟨_,C,_,_,hC,hrow⟩ := Power.rows_of_current ht
  have hc := zero_lt_one.trans_le hC
  have hh := zero_lt_one.trans_le hA
  let W := A * (32*C)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨max (2 * W^2) (axial (XY.freeState (betaChi/2)) 36)⁻¹,
    lt_max_of_lt_left (by positivity),?_⟩
  intro b o l d hd hm σ x hx y hy
  have hf := Active.band b
  have hn := hf.twoPoint_nonneg (y-x)
  rcases lt_or_ge (gap x y) 12 with hs|hs
  · exact (short b _ hs).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hn)
  let r := (gap x y - 2) / 2
  have hgap : 2*r+1 < gap x y := by unfold r; omega
  have he := offset_diameter hx hy
  have hr : 1 ≤ r := by unfold r; omega
  have he' : l + r ≤ d := by unfold r; omega
  have he₈ : 8*r ≤ d := by unfold r; omega
  have sub (z) (hz : z ∈ offset o l) : move z (box r) ⊆ move o (box d) :=
    Prediction.move_inside ((Nat.add_le_add_right (gap_le.mpr (offset_subset o l hz)) _).trans he')
  have hrm := (mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr (show r ≤ d by omega))
    (Thermal.m_nonneg (Length.in_band b.property))).trans hm
  have hB : Dose.arm b (box r) 0 ≤ W * Real.sqrt (axial (XY.freeState b) (8*r)) := by
    refine (ha b r r hr le_rfl (by omega) hrm).trans ?_
    rw [show W = A * (32*C) from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Probe.eight_leg (hrow b b.property d hm) hr he₈) hh.le
  have hq : axial (XY.freeState b) (8*r) ≤ twoPoint (XY.freeState b) (y-x) :=
    hf.magnetic_order.axis_le ((NonGaussian.Charge.Cube.l1_le
      (NonGaussian.Charge.Tail.radius_le.mp (le_refl (gap x y)))).trans (by unfold r; omega))
  refine (pair_separated b (sub x hx) (sub y hy) hgap σ).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hn)
  have hh' := Dose.arm_nonneg (Length.in_band b.property).1.le
    (show (0:Site) ∈ box r from Critical.mem_box_norm.mpr (by simp))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh' hB 2) zero_le_two).trans ?_
  rw [mul_pow, Real.sq_sqrt (hf.axial_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
