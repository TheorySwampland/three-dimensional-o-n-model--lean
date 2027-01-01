module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Bill

/-! The unmarked preparation and the reserved magnetic readings assemble to the original bill. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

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

open Translation.Packet (grid seedRegister remaining)
open Attach (starts)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {f : Finset Site → ℂ} {y : ℝ}

omit [Fintype A] [Nonempty A] in
theorem Prepared.bill (h : Prepared m H U N Z t g L D₀ κ c)
    (hy : y ≤ exp (c*N))
    (hf : ∀ W ∈ starts (grid Z.zone h.nonneg) (seedRegister m M) Z.zone,
      Final m H U t (read g) (feeAt L D₀) (lastCost L D₀ N t) B 0 (Packet.root m M W)
        (remaining Z h.nonneg (seedRegister m M) W) (inserted f W) (refundAt κ W) N) :
    Bill m H U N Z M t g f (feeAt L D₀) κ (tariff m H L κ*‖t‖) B y :=
  ⟨h.nonneg,h.plain,h.empty,h.legal,h.price,h.first,
    mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _),
    _,_,hy,h.terminal,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
