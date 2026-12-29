module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
import Mathlib.Tactic.Linarith

/-! A uniform lower bound on the aligned response in the original
lattice. It follows from two disjoint resamplings in the free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open scoped InnerProductSpace
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Threshold (axial)
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Relay (alignedMean reading)
open Thermal.Dose (arm arm_charge arm_translate arm_antitone arm_nonneg)
open Prediction (siteTest site_local gap gap_le gap_triangle gap_self gap_symm)

variable {r R : ℕ} {x y : Site}

private theorem center (x : Site) (r : ℕ) : x ∈ move x (box r) :=
  gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))

private theorem separated (h : 2 * r + 1 < gap x y) :
    Disjoint (neighborhood (move x (box r))) (move y (box r)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have hxz := gap_le.mpr (Prediction.surround x r hz)
  have hyz := gap_le.mpr hz'
  have := gap_triangle x z y
  rw [gap_symm z y] at this
  omega

private theorem site_bound {β : ℝ} {U : Finset Site} (hβ : 0 ≤ β) (hx : x ∈ U) (i : Fin 2)
    (σ : SpinConfiguration 2) : |resample β U (siteTest x i) σ| ≤ arm β U x := by
  let a : ↥U := ⟨x,hx⟩
  let e : Spin 2 := ⟨EuclideanSpace.single i 1, by
    rw [Metric.mem_sphere,dist_zero_right]
    erw [EuclideanSpace.single,PiLp.norm_single,norm_one]⟩
  let p := XY.evaluation a
  let μ := updateLaw β U σ
  have he : siteTest x i = observe (XY.chargeTest p (XY.point e)⁻¹) := by
    ext τ
    change (τ x).val i = XY.re (XY.point (τ x) * (XY.point e)⁻¹)
    rw [← div_eq_mul_inv, ← XY.inner_eq]
    simp only [e]
    erw [EuclideanSpace.inner_single_right]
    simp
  obtain ⟨u,hu⟩ := XY.exists_align (XY.moment μ p)
  rw [he,← integral_updateLaw,arm_charge β a]
  change |readings μ (observe (XY.chargeTest p (XY.point e)⁻¹))| ≤ _
  calc
    _ ≤ ‖XY.moment μ p‖ := by
      rw [XY.readings_charge]
      simpa only [norm_mul, Circle.norm_coe, mul_one] using
        Complex.abs_re_le_norm (XY.moment μ p * (((XY.point e)⁻¹ : Circle) : ℂ))
    _ = readings μ (observe (XY.chargeTest p u)) := by
      rw [XY.readings_charge, hu, Complex.ofReal_re]
    _ ≤ _ := by
      simp only [μ, readings, XY.plusLaw, integral_updateLaw]
      exact XY.resample_charge_le hβ le_rfl (Finset.Subset.refl U) p u σ

private theorem exterior_pair (β : Length.Band) (A : Finset Site)
    (F G : C(SpinConfiguration 2,ℝ)) (hG : ∀ σ η, G (fillRegion A σ η) = G σ) :
    (∫ σ, F σ * G σ ∂(XY.freeState β).toMeasure) =
      ∫ σ, resample β A F σ * G σ ∂(XY.freeState β).toMeasure := by
  have hg := free_isGibbs (XY.freeState_free (Length.in_band β.property).1.le)
  simpa only [ContinuousMap.mul_apply, ExternalField.resample_mul_exterior β A F G hG]
    using Stiffness.Window.integral_resample hg A (F*G)

/-- Two separated spins can be resampled one box at a time, so their
coordinate correlation is bounded by the product of aligned responses. -/
theorem separated_pair (β : Length.Band) (h : 2 * r + 1 < gap x y)
    (i : Fin 2) :
    (∫ σ, (σ x).val i * (σ y).val i ∂(XY.freeState β).toMeasure) ≤ arm β (box r) 0 ^ 2 := by
  let A := move x (box r)
  let B := move y (box r)
  let f := siteTest x i
  let g := siteTest y i
  let R : C(SpinConfiguration 2, ℝ) := ⟨_, continuous_resample β A f⟩
  have hd := Finset.disjoint_left.mp (separated h)
  have hy : y ∉ A := fun hy => hd (subset_neighborhood _ hy) (center y r)
  have hg (σ : SpinConfiguration 2) (η : Pattern 2 A) :
      g (fillRegion A σ η) = g σ := by
    change (fillRegion A σ η y).val i = (σ y).val i
    simp [fillRegion, hy]
  have hr (σ : SpinConfiguration 2) (η : Pattern 2 B) :
      R (fillRegion B σ η) = R σ := by
    apply site_local β (center x r)
    intro z hz
    exact dite_eq_right (hd hz)
  have e : (∫ σ, (σ x).val i * (σ y).val i ∂(XY.freeState β).toMeasure) =
      ∫ σ, resample β B g σ * R σ ∂(XY.freeState β).toMeasure := by
    refine (exterior_pair β A f g hg).trans ?_
    change (∫ σ, R σ * g σ ∂(XY.freeState β).toMeasure) = _
    simp_rw [mul_comm (R _) (g _)]
    exact exterior_pair β B g R hr
  rw [e]
  have hb := Length.in_band β.property
  have b (z : Site) (σ : SpinConfiguration 2) :
      |resample β (move z (box r)) (siteTest z i) σ| ≤ arm β (box r) 0 :=
    (site_bound hb.1.le (center z r) i σ).trans (arm_translate β (box r) z).le
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := arm β (box r) 0 ^ 2) ?_).trans_eq
    (by simp)
  refine ae_of_all _ fun σ => ?_
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (b y σ) (b x σ) (abs_nonneg _) ((abs_nonneg _).trans (b y σ))

theorem axial_arm (β : Length.Band) (h : 2 * r + 1 < R) :
    Real.sqrt (axial (XY.freeState β) R) / 2 ≤ arm β (box r) 0 := by
  let z : Site := Pi.single 0 (R : ℤ)
  have hz : gap 0 z = R := by
    have hm : (gap 0 z : ℝ) = R := by
      rw [Prediction.gap_cast, dist_zero_right]
      simp [z, Pi.norm_single]
    exact_mod_cast hm
  have hpair := separated_pair β (x := 0) (y := z) (h.trans_eq hz.symm) 0
  have hr := (Length.Return.Active.band β).regular.reflection
  have hs := (Length.Return.Active.band β).regular.symmetric
  have he := hs.coordinate_pair hr.stationary 0 0 z
  rw [sub_zero] at he
  change _ = axial (XY.freeState β) R / ((2 : ℕ) : ℝ) at he
  erw [he, Nat.cast_ofNat] at hpair
  have ha := arm_nonneg (Length.in_band β.property).1.le
    (show (0 : Site) ∈ box r from Critical.mem_box_norm.mpr (by simp))
  apply le_of_sq_le_sq _ ha
  rw [div_pow, Real.sq_sqrt ((Length.Return.Active.band β).axial_nonneg R)]
  linarith [sq_nonneg (arm β (box r) 0)]

/-- A single bound valid across the trial window, using an auxiliary box
of twice the parent radius around each test site. -/
theorem arm_lower (β : Length.Band) (c : Site) (hr : 1 ≤ r)
    (hx : x ∈ move c (box r)) :
    Real.sqrt (axial (XY.freeState β) (8 * r)) / 2 ≤ arm β (move c (box r)) x := by
  have hs : move c (box r) ⊆ move x (box (2 * r)) :=
    Prediction.move_inside (by
      rw [gap_symm x c]
      have := gap_le.mpr hx
      omega)
  have hu := arm_antitone (Length.in_band β.property).1.le hs hx
  rw [arm_translate] at hu
  exact (axial_arm β (by omega : 2 * (2 * r) + 1 < 8 * r)).trans hu

variable {F : Finset Site} {a : ℝ}

theorem aligned_reading (β : Length.Band) (Λ F : Finset Site) (a : ℝ) :
    alignedMean β Λ (reading F a) = a / F.card * ∑ x ∈ F, arm β Λ x := by
  have hi (x : Site) : Integrable (fun σ : SpinConfiguration 2 => ⟪(σ x).val,XY.axis.val⟫_ℝ)
      (XY.plusLaw β Λ).toMeasure :=
    ((continuous_spin 2 x).inner continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold alignedMean
  simp_rw [reading, real_inner_comm _ XY.axis.val, real_inner_smul_left, sum_inner]
  rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
  rfl

theorem aligned_lower (β : Length.Band) (c : Site) (hr : 1 ≤ r)
    (hF : F ⊆ move c (box r)) (hn : F.Nonempty) (ha : 0 ≤ a) :
    a * (Real.sqrt (axial (XY.freeState β) (8 * r)) / 2) ≤
      alignedMean β (move c (box r)) (reading F a) := by
  rw [aligned_reading β]
  have h : (F.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hn)).ne'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum
    (s := F) (fun _ hx => arm_lower β c hr (hF hx))) (by positivity : 0 ≤ a / (F.card : ℝ)))
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe
end
