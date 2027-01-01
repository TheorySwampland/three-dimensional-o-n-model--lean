module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Bill

/-! A funded reversal can be used at a single marked point once the endpoint pays the requested amplification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal


open Reference Finset
open Acceleration.Register
open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value capacity
  grid seedRegister firstRegister remaining)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open Attach (starts sumRate)
open scoped Classical Topology
open Real (exp log)
open Filter Metric

variable {m j n N k : ℕ} {H r u δ s B c v κ C y : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site}
    {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ}

variable {F : Test A} {L G : ℂ → Finset Site → ℂ}

theorem Program.bill (h : Program m H U N Z M F G L w s κ C B c)
    (ht : t ∈ ball (0:ℂ) s) (hy : y ≤ exp (c*N)) :
    Bill m H U N Z M t (G t) (L t) w κ (C*‖t‖) B y := by
  obtain ⟨d,he,hf⟩ := h.terminal t ht
  exact ⟨h.nonneg,h.plain,(h.start t ht).empty,h.legal t ht,h.price.tariff h.nonneg ht,
    h.first,mul_le_mul_of_nonneg_right h.cost (norm_nonneg _),d,c,hy,he,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
