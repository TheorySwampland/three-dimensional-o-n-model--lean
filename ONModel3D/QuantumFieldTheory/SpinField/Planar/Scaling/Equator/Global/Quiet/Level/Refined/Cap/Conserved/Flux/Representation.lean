module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Annulus.Operator
import Mathlib.Tactic.Positivity

/-! The conserved slice and a central magnetic leg have a Riesz representative uniform throughout the fixed transition shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.Insertion.Radial.Mirror (marked marked_shell)
open Stress.WardFlux.Single
open Compressed (moved)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
variable {Q : FieldLaw 2} (u : System Q Δ) (hw : Annulus.WickLaw Q Δ)
local notation "H" => magneticExtension (normalizedKernel Q)
variable {W : Family (Space (magneticExtension (normalizedKernel Q)) Δ)}
include u hw

theorem pairing_bound (h : Slice H Δ d W) (a b : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ z ∈ transition, ∀ {ι : Type} [Fintype ι]
      (w : ι → Word) (c : ι → ℝ),
      |∑ j, c j * pairingValue (kernel H Δ d W) Δ i a b z (w j)| ≤
        C * ‖combine w c (vector H Δ)‖ := by
  obtain ⟨C,hC,hP⟩ := Annulus.operator u hw
  let A := (32:ℝ)^(Δ+d)
  have hA : 0 < A := by unfold A; positivity
  let v := W a b
  refine ⟨A * ‖v‖ * C + 1,by positivity,?_⟩
  intro i z hz ι _ w c
  obtain ⟨h₁,h₂⟩ := marked_shell hz
  obtain ⟨P,hp,he⟩ := hP _ h₁ h₂ i
  let f := A * radius (marked z)^(2*Δ)
  have hΔ := one_half_pos.trans hw.lower
  have hr : 0 < radius (marked z) := lt_of_lt_of_le (by norm_num) h₁
  have hd : 0 < f := mul_pos hA (Real.rpow_pos_of_pos hr _)
  have hd' : f ≤ A := mul_le_of_le_one_right hA.le
    (Real.rpow_le_one hr.le (h₂.trans (by norm_num)) (by positivity))
  have hc := u.geometry.conformal
  have hb := u.geometry.bounded
  have hf : (∑ j, c j * pairingValue (kernel H Δ d W) Δ i a b z (w j)) =
      f * ⟪v,P (combine w c (moved H Δ z))⟫ := by
    rw [combine,map_sum,inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [marked_packet hc hb h hz i P he,map_smul,real_inner_smul_right]
    exact mul_left_comm _ _ _
  rw [hf,abs_mul,abs_of_pos hd]
  let g := combine w c (moved H Δ z)
  refine (mul_le_mul hd' (abs_real_inner_le_norm v (P g)) (abs_nonneg _) hA.le).trans ?_
  rw [← mul_assoc]
  have hm := (P.le_opNorm g).trans (mul_le_mul hp
    (Compressed.moved_bound hc hb (transition_width hz).2 w c) (norm_nonneg _) hC.le)
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A * ‖v‖)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem representation (h : Slice H Δ d W) :
    Nonempty (Representation H (kernel H Δ d W) Δ) := by
  classical
  let F := kernel H Δ d W
  choose C hC hb using pairing_bound u hw h
  have hv (i : Fin 2) (a b : Fin 3) (z : Point 2) :
      ∃ v : Space H Δ, ‖v‖ ≤ C a b ∧ (z ∈ transition → ∀ w : Word,
        ⟪v,vector H Δ w⟫ = pairingValue F Δ i a b z w) := by
    by_cases hz : z ∈ transition
    · have he (p : Raw) :
          ‖lin (pairingValue F Δ i a b z) p‖ ≤ C a b * ‖lift H Δ p‖ := by
        rw [← lin_vector,lin_combine,lin_combine]
        simpa only [combine,smul_eq_mul,Real.norm_eq_abs] using
          hb a b i z hz (fun j : p.support => j.val) (fun j => p j.val)
      obtain ⟨v,hv,hr⟩ := riesz_word (hC a b).le he
      exact ⟨v,hv,fun _ => hr⟩
    exact ⟨0,by rw [norm_zero]; exact (hC a b).le,fun h => (hz h).elim⟩
  choose J hJ hr using hv
  refine ⟨⟨J,fun i a b => ⟨C a b,hC a b,hJ i a b⟩,?_⟩⟩
  intro m i l y hy a b z hz
  rw [state,dite_eq_left hy]
  exact hr i a b z hz (hy.word l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
