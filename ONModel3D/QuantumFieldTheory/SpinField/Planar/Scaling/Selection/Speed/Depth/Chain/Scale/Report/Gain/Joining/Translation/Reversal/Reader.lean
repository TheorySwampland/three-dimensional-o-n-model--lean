module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Recorded

/-! A graph-level realization supplies the ordinary packet control at every stage of the scalar transfer. -/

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

def Realized (Φ : Frame ι) (m : ℕ) (H : ℝ) (U : ℕ → Finset Site)
    (g : Finset Site → ℂ) (t : ℂ) (L D₀ : ℝ) (j : ℕ) :=
  ∀ T ∈ packets H (labels H U (j+1)), T ≠ ∅ →
    Recorded Φ (feeAt L D₀ (j+1)) T (rise m H U (read g) t j T)

theorem Realized.unpriced (h : Realized Φ m H U g t L D₀ j) :
    Unpriced m H U g t L D₀ j :=
  fun T hT he => (h T hT he).bound

theorem recorded_point {P : Fin T.card → Finset Site} (e : Fin T.card ≃ ↥T)
    (R : Precision.Forest.Read (totalPrice Φ u r P η)) (x : ∀ i, Fiber Φ u r (P i))
    (hx : ∀ i, 2*‖Acceleration.Support.point η (x i)‖ ≤ ‖ω (e i).val‖) :
    Recorded Φ ω T ↑(R.value x) := by
  refine ⟨u,r,η,e,P,R,fun i => Acceleration.Scalar.embed _
    (Acceleration.Support.point η (x i)),fun i => ?_,?_⟩
  · rw [Acceleration.Scalar.embed_norm]
    exact hx i
  rw [extend_real (operator R) (fun i => Acceleration.Support.point η (x i)),operator_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
