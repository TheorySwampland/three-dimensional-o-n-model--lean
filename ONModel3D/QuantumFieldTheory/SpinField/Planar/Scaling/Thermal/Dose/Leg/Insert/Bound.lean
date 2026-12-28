module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Minus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Pairing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Norm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Iterate

/-! The geometric buffer estimate at one cluster law uses
only the separated Wick bound of that law. It never requires
a full scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (hw : WordBound Q)
include h hw

theorem cylinder (a : Word) {b : Fin a.length → ℝ} (hb : Control Δ a b)
    (hs : ∀ j, radius (a.point j) ≤ 1/2) :
    (∏ i, b i) * ‖basis (magneticExtension r.K) Δ a‖ ≤ price Δ ^ a.length := by
  have hΔ : 0 < Δ := by linarith only [r.lower]
  have hk := (congrFun (magneticExtension_spin r.K _ (Fin.append a.label a.label))
    _).trans_le (Sphere.wick r hw _ (a.joint_distinct a))
  have hl (i : Fin (a.length+a.length)) : 0 ≤ Fin.append b b i ∧ Fin.append b b i ≤ 1 := by
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ⟨(hb.pos i).le,hb.le i⟩
    | right i => rw [Fin.append_right]; exact ⟨(hb.pos i).le,hb.le i⟩
  have hu := weighted_cylinder (G := magneticExtension r.K) _ _ (price_one_le Δ) hk
    (fun i => (hl i).1) (fun i => (hl i).2) (hb.doubled hΔ hs)
  apply le_of_sq_le_sq _ (pow_nonneg (price_pos _).le _)
  rw [mul_pow,← real_inner_self_eq_norm_sq,basis_inner h.conformal]
  rw [Fin.prod_univ_add,pow_add] at hu
  simpa only [Fin.append_left,Fin.append_right,sq] using hu

theorem orbit (hz : radius z = 1/2) (i : Fin 2) (a : Word) :
    ∃ B : ℝ, ∀ m : ℕ, ‖basis (magneticExtension r.K) Δ (((step hz i)^[m]) a)‖ ≤
      B * price Δ ^ m := by
  obtain ⟨b,hb⟩ := control (by linarith only [r.lower] : 0 < Δ) a
  have hp : 0 < ∏ j, b j := Finset.prod_pos fun j _ => hb.pos j
  let C := price Δ ^ a.length / ∏ j,b j
  refine ⟨max ‖basis (magneticExtension r.K) Δ a‖ C,fun m => ?_⟩
  cases m with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,mul_one] using
      le_max_left ‖basis (magneticExtension r.K) Δ a‖ C
  | succ m =>
    let v := ((step hz i)^[m+1]) a
    obtain ⟨hv,d,hd,he⟩ := iter_control r.lower hz i a hb (m+1)
    have hs : ∀ j, radius (v.point j) ≤ 1/2 := by
      unfold v
      rw [Function.iterate_succ_apply']
      exact small_step hz i _
    have hu := cylinder r h hw v hd hs
    change v.length = a.length + (m+1) at hv
    rw [he,hv,pow_add] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ C)
      (pow_nonneg (price_pos Δ).le _))
    unfold C
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
