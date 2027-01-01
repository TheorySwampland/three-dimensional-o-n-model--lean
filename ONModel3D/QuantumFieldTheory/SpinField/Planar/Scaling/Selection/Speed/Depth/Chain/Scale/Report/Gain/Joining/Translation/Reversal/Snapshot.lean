module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Circle

/-! Only the unstripped forest is read on the circle. Its agreement with the physical table is needed near the real origin. -/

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

variable {G : ℂ → Finset Site → ℂ} {F : ℂ → ℂ}

def picture (m : ℕ) (H : ℝ) (U : ℕ → Finset Site)
    (G : ℂ → Finset Site → ℂ) (j : ℕ) (T : Finset (Finset Site)) (t : ℂ) :=
  Packet.restore t (rise m H U (read (G t)) t j) T

structure Snapshot (Φ : Frame ι) (ω : Finset Site → ℂ)
    (T : Finset (Finset Site)) (s : ℝ) (f : ℂ → ℂ) : Prop where
  reads : ∃ F : ℂ → ℂ, (∀ w ∈ closedBall (0:ℂ) s, AnalyticAt ℂ F w) ∧
    (∀ᶠ x : ℝ in 𝓝 0, f x = F x) ∧
    ∀ w, ‖w‖ = s → Recorded Φ (Packet.weight ω w) T (F w)

theorem Snapshot.unscale (h : Snapshot Φ ω T s (fun w => w^size T * F w))
    (hs : 0 < s) (ht : ‖t‖ ≤ s)
    (hf : ∀ w ∈ closedBall (0:ℂ) s, AnalyticAt ℂ F w) :
    ‖F t‖ ≤ ∏ X ∈ T, ‖ω X‖ := by
  obtain ⟨A,ha,he,hh⟩ := h.reads
  have hz := real_extension (f := fun w => w^size T * F w) hs
    (fun w hw => (analyticAt_id.pow _).mul (hf w hw)) ha he
  refine remove_power (k := size T) hs ht hf (fun w hw => ?_)
  have he' : w^size T * F w = A w := hz (show w ∈ closedBall (0:ℂ) s by simpa using hw.le)
  rw [he',mul_comm]
  simpa only [Packet.weight,norm_mul,norm_pow,hw,prod_mul_distrib,prod_pow_eq_pow_sum,size]
    using (hh w hw).bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
