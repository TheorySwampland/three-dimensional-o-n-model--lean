module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation

/-! Each power of a spin costs one arm per copy. The exchange bound
counts the repeated labels of the common exterior vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical NonGaussian.Bridge NonGaussian.Bridge.Arm
open Stress Stress.Fixed Detect
open Detect (gibbsAverage freeCube prediction)
open Dose (arm arm_charge)
open Dose.Ghost (graph relative_fourier)

variable {Λ : Finset Site} {β : ℝ}

theorem pair_power {I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E) (x y : I) (m : ℕ) :
    XY.fourier g.charge g.coupling ((evaluation x / evaluation y)^m) ≤
      m.factorial * XY.fourier g.charge g.coupling (evaluation x / evaluation y)^m := by
  induction m with
  | zero => simp [XY.fourier_one]
  | succ m ih =>
    let a := evaluation x / evaluation y
    have he : a^(m+1) / 1 = evaluation x * labels (List.replicate m x) /
        labels (List.replicate (m+1) y) := by
      simp only [a,div_one,div_pow,labels,List.map_replicate,List.prod_replicate]
      rw [pow_succ' (evaluation x)]
    have h := fourier_leg g g.nonneg _ _ x _ _ he
    have hstep : a^(m+1) * evaluation y / evaluation x = a^m := by
      rw [pow_succ,mul_assoc,show a * evaluation y = evaluation x from div_mul_cancel _ _,mul_div_cancel_right]
    rw [XY.fourier_one,mul_one,legSum,List.map_replicate,List.sum_replicate,nsmul_eq_mul,hstep,
      one_mul] at h
    have ha := fourier_nonneg g.charge g.nonneg (evaluation x / evaluation y)
    refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih ha)
      (Nat.cast_nonneg _)).trans_eq ?_)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

theorem power_arm (hβ : 0 ≤ β) (x : ↥Λ) (m : ℕ) :
    readings (plusLaw β Λ) (observe (chargeTest (evaluation x ^ m) 1)) ≤
      m.factorial * arm β Λ x.val ^ m := by
  rw [readings_charge_one,plusLaw_moment β (Finset.Subset.refl Λ),← Dose.Ghost.arm_eq hβ x,
    response_one]
  refine le_trans (le_of_eq ?_) (pair_power (graph Λ hβ) (some x) none m)
  symm
  apply relative_fourier hβ
  intro z
  change ((evaluation (some x) / evaluation none)^m : Charge (Option ↥Λ)) z =
    (evaluation x ^ m) (StatisticalMechanics.Susceptibility.Average.Rotor.relative ↥Λ z)
  simp only [ContinuousMonoidHom.pow_apply]
  rfl

private theorem part_test {q : Charge Site} {Q : Charge ↥Λ}
    (he : ∀ z : Site → Circle, q z = Q (fun i => z i.val)) (j : Fin 2) :
    ∃ z : Circle, part q j = ⇑(observe (chargeTest Q z)) := by
  let t : Circle := ⟨-Complex.I,by
    change -Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_neg,Complex.norm_I]⟩
  refine ⟨if j = 0 then 1 else t,?_⟩
  funext σ
  let u := Q (fun i => point (σ i.val))
  change part q j σ = re (u * if j = 0 then 1 else t)
  simp only [part,turn,he]
  split
  · rw [mul_one]; rfl
  rw [real_mul]
  change im u = re u * (-Complex.I).re - im u * (-Complex.I).im
  simp

theorem size_aligned (hβ : 0 ≤ β) {r : ℕ} {q : Charge Site} {Q : Charge ↥(box (r-1))}
    (he : ∀ z : Site → Circle, q z = Q (fun i => z i.val)) :
    size β q r ≤ readings (plusLaw β (box (r-1))) (observe (chargeTest Q 1)) := by
  let L := readings (plusLaw β (box (r-1))) (observe (chargeTest Q 1))
  have h (j : Fin 2) : prediction β (part q j) r ≤ L := by
    obtain ⟨z,hz⟩ := part_test he j
    rw [hz,Detect.prediction]
    let F := observe (chargeTest Q z)
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_const L) ?_).trans_eq (by simp)
    refine .of_forall fun σ => ?_
    change |∫ τ, F τ ∂(updateLaw β (box (r-1)) σ).toMeasure| ≤ _
    rw [integral_updateLaw]
    exact Infrared.Endpoint.charge hβ _ z σ
  exact max_le (h 0) (h 1)

theorem size_power (hβ : 0 ≤ β) (r m : ℕ) :
    size β (evaluation 0 ^ m) r ≤ m.factorial * arm β (box (r-1)) 0 ^ m := by
  let x : ↥(box (r-1)) := ⟨0,mem_box_norm.mpr (by simp)⟩
  refine (size_aligned (Q := evaluation x ^ m) hβ ?_).trans (power_arm hβ x m)
  intro z
  simp only [ContinuousMonoidHom.pow_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
