module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Annulus.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Norm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Iterate
import Mathlib.Tactic.Linarith

/-! The symmetric half-radius insertion has geometric orbit bounds for both magnetic colours and arbitrary word length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus

open Critical QFTInfra.Foundation Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress (magneticExtension)
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {z : Point 2}
local notation "K₀" => normalizedKernel Q
local notation "G₀" => magneticExtension (normalizedKernel Q)
variable (s : System Q Δ)


variable (hw : WickLaw Q Δ)
include s hw

theorem bound (a : Word) {b : Fin a.length → ℝ} (hb : Control Δ a b)
    (hs : ∀ j, radius (a.point j) ≤ 1/2) :
    (∏ i, b i) * ‖basis G₀ Δ a‖ ≤ price Δ ^ a.length := by
  have hΔ : 0 < Δ := by linarith only [hw.lower]
  have hk := (congrFun (Stress.magneticExtension_spin K₀ _ (Fin.append a.label a.label))
    _).trans_le (hw.bound _ (a.joint_distinct a))
  have hl (i : Fin (a.length+a.length)) : 0 ≤ Fin.append b b i ∧ Fin.append b b i ≤ 1 := by
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ⟨(hb.pos i).le,hb.le i⟩
    | right i => rw [Fin.append_right]; exact ⟨(hb.pos i).le,hb.le i⟩
  have hu := weighted_cylinder (G := G₀) _ _ (price_one_le Δ) hk
    (fun i => (hl i).1) (fun i => (hl i).2) (hb.doubled hΔ hs)
  apply le_of_sq_le_sq _ (pow_nonneg (price_pos _).le _)
  rw [mul_pow,← real_inner_self_eq_norm_sq,basis_inner s.geometry.conformal]
  rw [Fin.prod_univ_add,pow_add] at hu
  simpa only [Fin.append_left,Fin.append_right,sq] using hu

theorem orbit (hz : radius z = 1/2) (i : Fin 2) (a : Word) :
    ∃ B : ℝ, ∀ m : ℕ, ‖basis G₀ Δ (((step hz i)^[m]) a)‖ ≤ B * price Δ ^ m := by
  obtain ⟨b,hb⟩ := control (by linarith only [hw.lower] : 0 < Δ) a
  have hp : 0 < ∏ j, b j := Finset.prod_pos fun j _ => hb.pos j
  let C := price Δ ^ a.length / ∏ j,b j
  refine ⟨max ‖basis G₀ Δ a‖ C,fun m => ?_⟩
  cases m with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,mul_one] using
      le_max_left ‖basis G₀ Δ a‖ C
  | succ m =>
    let v := ((step hz i)^[m+1]) a
    obtain ⟨hv,d,hd,he⟩ := iter_control hw.lower hz i a hb (m+1)
    have hs : ∀ j, radius (v.point j) ≤ 1/2 := by
      unfold v
      rw [Function.iterate_succ_apply']
      exact small_step hz i _
    have hu := bound s hw v hd hs
    change v.length = a.length + (m+1) at hv
    rw [he,hv,pow_add] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ C)
      (pow_nonneg (price_pos Δ).le _))
    unfold C
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Annulus
end
