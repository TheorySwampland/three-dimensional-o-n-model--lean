module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation

/-! Two spins in a single box. Repeated legs on the first site are
paid for by the one-arm probability, while a single opposite leg
only requires the aligned two-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge NonGaussian.Bridge.Arm
open Dose (arm pair)
open Dose.Ghost (graph relative_fourier pair_plus arm_eq)
open StatisticalMechanics.Susceptibility.Average.Rotor (relative)

variable {β : ℝ} {r : ℕ} {x y : Site}

private theorem mixed {I E : Type} [Fintype I] [Fintype E]
    (g : NonGaussian.Bridge.Graph I E) (x y z : I) (m : ℕ) :
    XY.fourier g.charge g.coupling
      (evaluation y / evaluation z * (evaluation x / evaluation z)^m) ≤
        (m+1).factorial * response g 1 y z * response g 1 x z ^ m := by
  let a := evaluation x / evaluation z
  let b := evaluation y / evaluation z
  have he : b * a^m / 1 = evaluation y * labels (List.replicate m x) /
      labels (List.replicate (m+1) z) := by
    simp only [a,b,div_one,div_pow,labels,List.map_replicate,List.prod_replicate]
    rw [div_mul_div_comm,pow_succ' (evaluation z)]
  have h := fourier_leg g g.nonneg _ _ y _ _ he
  have hstep : b * a^m * evaluation z / evaluation y = a^m := by
    rw [mul_comm b,mul_assoc,show b * evaluation z = evaluation y from div_mul_cancel _ _,
      mul_div_cancel_right]
  rw [XY.fourier_one,mul_one,legSum,List.map_replicate,List.sum_replicate,nsmul_eq_mul,hstep,
    one_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pair_power g x z m) (fourier_nonneg g.charge g.nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [response_one,response_one,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem size_same (hβ : 0 ≤ β) (hx : x ∈ box (r-1)) (hy : y ∈ box (r-1)) :
    size β (evaluation x * evaluation y) r ≤
      2 * arm β (box (r-1)) x * arm β (box (r-1)) y := by
  let X : ↥(box (r-1)) := ⟨x,hx⟩
  let Y : ↥(box (r-1)) := ⟨y,hy⟩
  refine (size_aligned (Q := evaluation X * evaluation Y) hβ (fun _ => rfl)).trans ?_
  rw [readings_charge_one,plusLaw_moment β (Finset.Subset.refl _)]
  have h := mixed (graph (box (r-1)) hβ) (some Y) (some X) none 1
  rw [pow_one,pow_one,arm_eq,arm_eq] at h
  norm_num [Nat.factorial] at h
  refine le_trans (le_of_eq ?_) h
  exact (relative_fourier hβ _ _ _ fun _ => rfl).symm

theorem size_opposite (hβ : 0 ≤ β) (hx : x ∈ box (r-1)) (hy : y ∈ box (r-1)) (m : ℕ) :
    size β (evaluation x / evaluation y * evaluation x ^ m) r ≤
      (m+1).factorial * pair (plusLaw β (box (r-1))) y x * arm β (box (r-1)) x ^ m := by
  let Λ := box (r-1)
  let X : ↥Λ := ⟨x,hx⟩
  let Y : ↥Λ := ⟨y,hy⟩
  let q := evaluation X / evaluation Y * evaluation X ^ m
  refine (size_aligned (Q := q) hβ ?_).trans ?_
  · intro z
    simp only [q,ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.pow_apply]
    rfl
  rw [readings_charge_one,plusLaw_moment β (Finset.Subset.refl _)]
  let g := graph Λ hβ
  let a := evaluation (some Y) / evaluation (some X) *
    (evaluation (none : Option ↥Λ) / evaluation (some X)) ^ m
  have h := mixed g none (some Y) (some X) m
  rw [response_comm g 1 none] at h
  change XY.fourier g.charge g.coupling a ≤ _ at h
  rw [← XY.Current.fourier_inv _ _ a] at h
  unfold g at h
  rw [arm_eq,pair_plus] at h
  refine le_trans (le_of_eq ?_) h
  symm
  apply relative_fourier hβ
  intro z
  change (a z)⁻¹ = q (relative ↥Λ z)
  simp only [a,q,ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.pow_apply]
  change (z (some Y) / z (some X) * (z none / z (some X)) ^ m)⁻¹ =
    z (some X) / z none / (z (some Y) / z none) * (z (some X) / z none) ^ m
  rw [div_div_div_cancel_right,mul_inv,inv_div,← inv_pow,inv_div]

theorem size_pair (hβ : 0 ≤ β) (hx : x ∈ box (r-1)) (hy : y ∈ box (r-1)) :
    size β (evaluation x / evaluation y) r ≤ pair (plusLaw β (box (r-1))) y x := by
  simpa using size_opposite hβ hx hy 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
