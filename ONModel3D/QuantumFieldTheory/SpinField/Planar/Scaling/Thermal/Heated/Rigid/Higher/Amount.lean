module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Pieces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Patch
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation

/-! Aligned boundary bounds hold uniformly before the integration
over the outer wall. This supplies higher moment estimates for both
real parts and for coincident pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube Row)
open NonGaussian (betaChi)
open Dose.Prediction (Clear Apart)
open Insertion (Products walls walls_bounded walls_depends average_translate)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Truncate (high Strong high_nonneg high_pow high_le_one high_wall)

variable {β : ℝ} {S R r : ℕ} {l : Observable → ℝ} {N C : ℝ}


open NonGaussian.Bridge NonGaussian.Bridge.Arm
open Dose (arm pair)
open Dose.Ghost (graph relative_fourier pair_plus arm_eq)
open StatisticalMechanics.Susceptibility.Average.Rotor (relative)

variable {x y : Site} {q : Charge Site}

def amount (β : ℝ) (q : Charge Site) (r : ℕ) : ℝ :=
  max (high β 128 (part q 0) r) (high β 128 (part q 1) r)

theorem amount_nonneg (β : ℝ) (q : Charge Site) (r : ℕ) : 0 ≤ amount β q r :=
  (high_nonneg ..).trans (le_max_left _ _)

theorem high_part (β : ℝ) (q : Charge Site) (r : ℕ) (j : Fin 2) :
    high β 128 (part q j) r ≤ amount β q r := by
  fin_cases j
  · exact le_max_left _ _
  exact le_max_right _ _

theorem amount_aligned (hβ : 0 ≤ β) {Q : Charge ↥(box (r-1))}
    (he : ∀ z : Site → Circle, q z = Q (fun i => z i.val)) :
    amount β q r ≤ readings (plusLaw β (box (r-1))) (observe (chargeTest Q 1)) := by
  let L := readings (plusLaw β (box (r-1))) (observe (chargeTest Q 1))
  have hL : 0 ≤ L := (size_nonneg ..).trans (size_aligned hβ he)
  have h (j : Fin 2) : high β 128 (part q j) r ≤ L := by
    obtain ⟨z,hz⟩ := part_test he j
    rw [hz]
    let F := observe (chargeTest Q z)
    refine le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) hL ?_
    rw [high_pow β (by decide : 0 < 128)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (integrable_const (L^128)) ?_).trans_eq (by simp)
    refine .of_forall fun σ => pow_le_pow_left₀ (abs_nonneg _) ?_ _
    change |∫ τ, F τ ∂(updateLaw β (box (r-1)) σ).toMeasure| ≤ _
    rw [integral_updateLaw]
    exact Infrared.Endpoint.charge hβ _ z σ
  exact max_le (h 0) (h 1)

theorem amount_evaluation (hβ : 0 ≤ β) (hx : x ∈ box r) :
    amount β (evaluation x) (2*r+1) ≤ reach β r := by
  let X : ↥(box (2*r+1-1)) := ⟨x,Cut.box_subset (by omega) hx⟩
  have hs := (amount_aligned (q := evaluation x) (Q := evaluation X) hβ (fun _ => rfl)).trans_eq
    (Dose.arm_charge β X).symm
  change amount β (evaluation x) (2*r+1) ≤ Dose.arm β (box (2*r+1-1)) x at hs
  rw [Nat.add_sub_cancel] at hs
  exact hs.trans (arm_local hβ hx)

theorem amount_inv (β : ℝ) (q : Charge Site) (r : ℕ) : amount β q⁻¹ r = amount β q r := by
  have h₀ : part q⁻¹ 0 = part q 0 := by
    funext σ
    change ((↑((turn q σ)⁻¹) : ℂ)).re = (turn q σ : ℂ).re
    rw [Circle.coe_inv_eq_conj,Complex.conj_re]
  have h₁ : part q⁻¹ 1 = (-1:ℝ) • part q 1 := by
    funext σ
    change ((↑((turn q σ)⁻¹) : ℂ)).im = (-1:ℝ) * (turn q σ : ℂ).im
    rw [Circle.coe_inv_eq_conj,Complex.conj_im,neg_one_mul]
  rw [amount,h₀,h₁,Ground.high_smul _ _ (by decide : 0 < 128),abs_neg,abs_one,one_mul]
  rfl

theorem amount_same (hβ : 0 ≤ β) (hx : x ∈ box (r-1)) (hy : y ∈ box (r-1)) :
    amount β (evaluation x * evaluation y) r ≤
      2 * arm β (box (r-1)) x * arm β (box (r-1)) y := by
  let X : ↥(box (r-1)) := ⟨x,hx⟩
  let Y : ↥(box (r-1)) := ⟨y,hy⟩
  refine (amount_aligned (Q := evaluation X * evaluation Y) hβ (fun _ => rfl)).trans ?_
  rw [readings_charge_one,plusLaw_moment β (Finset.Subset.refl _)]
  have h := mixed (graph (box (r-1)) hβ) (some Y) (some X) none 1
  rw [pow_one,pow_one,arm_eq,arm_eq] at h
  norm_num [Nat.factorial] at h
  refine le_trans (le_of_eq ?_) h
  exact (relative_fourier hβ _ _ _ fun _ => rfl).symm

theorem amount_pair (hβ : 0 ≤ β) (hx : x ∈ box (r-1)) (hy : y ∈ box (r-1)) :
    amount β (evaluation x / evaluation y) r ≤ pair (plusLaw β (box (r-1))) y x := by
  let X : ↥(box (r-1)) := ⟨x,hx⟩
  let Y : ↥(box (r-1)) := ⟨y,hy⟩
  refine (amount_aligned (Q := evaluation X / evaluation Y) hβ (fun _ => rfl)).trans_eq ?_
  rw [← Dose.pair_charge _ X Y,pair,pair]
  exact integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)

theorem amount_cost (hβ : β ∈ Set.Ioc 0 betaChi) (hx : x ∈ box r) (hy : y ∈ box r) :
    amount β (evaluation x / evaluation y) (2*r+1) ≤ pairCost β r x y ∧
    amount β (evaluation x * evaluation y) (2*r+1) ≤ pairCost β r x y := by
  have twice {z : Site} (h : z ∈ box r) : z ∈ box (2*r) := Cut.box_subset (by omega) h
  constructor
  · have h := amount_pair (r := 2*r+1) hβ.1.le (twice hx) (twice hy)
    rw [Nat.add_sub_cancel] at h
    exact h.trans (aligned_pair hβ.1.le hx hy)
  have h := amount_same (r := 2*r+1) hβ.1.le (twice hx) (twice hy)
  rw [Nat.add_sub_cancel,mul_assoc] at h
  have hh := mul_le_mul (arm_local hβ.1.le hx) (arm_local hβ.1.le hy)
    (Dose.arm_nonneg hβ.1.le (twice hy)) (reach_nonneg hβ.1.le _)
  rw [← sq] at hh
  exact (h.trans (mul_le_mul_of_nonneg_left hh zero_le_two)).trans
    (le_add_of_nonneg_left ((free_regular hβ).nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher
end
