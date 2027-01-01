module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Unpriced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Operator
import Mathlib.Tactic.Positivity

/-! Read each ordinary component on its individual supported graph space using the finite forest pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



open Network Network.Flow
open Acceleration.Support (Space Fiber)
open Acceleration.Scalar (Hull)
open Precision.Forest (totalPrice operator operator_norm operator_point)

variable {ι : Type} {Φ : Frame ι} {η : Wide} {T : Finset (Finset Site)}
    {ω : Finset Site → ℂ} {v₀ : ℂ}

def Recorded (Φ : Frame ι) (ω : Finset Site → ℂ) (T : Finset (Finset Site)) (v₀ : ℂ) :=
  ∃ (u r : ℝ) (η : Wide) (e : Fin T.card ≃ ↥T) (P : Fin T.card → Finset Site)
    (R : Precision.Forest.Read (totalPrice Φ u r P η)) (x : ∀ i, Hull (Space Φ u r (P i))),
    (∀ i, 2*‖x i‖ ≤ ‖ω (e i).val‖) ∧ v₀ = extend (operator R) x

theorem Recorded.bound (h : Recorded Φ ω T v₀) : ‖v₀‖ ≤ ∏ X ∈ T, ‖ω X‖ := by
  obtain ⟨u,r,η,e,P,R,x,hx,rfl⟩ := h
  have hh := (extend_norm (operator R)).trans (mul_le_of_le_one_right
    (by positivity) (operator_norm R))
  refine ((extend (operator R)).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right hh (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_)
  have he : (∏ i : Fin T.card, 2*‖x i‖) = (2:ℝ)^T.card * ∏ i, ‖x i‖ := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [← he,← prod_attach T (fun X => ‖ω X‖),show T.attach = (univ : Finset ↥T) by ext; simp,← e.prod_comp (fun X => ‖ω X.val‖)]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hx i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
