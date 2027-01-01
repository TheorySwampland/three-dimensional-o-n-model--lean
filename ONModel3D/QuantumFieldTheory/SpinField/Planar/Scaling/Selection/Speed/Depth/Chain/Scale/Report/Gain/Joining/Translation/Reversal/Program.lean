module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Funded

/-! The reversed input is priced once. Every activation and subsequent pressure uses its original finite domain. -/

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

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

open Translation.Packet (capacity)
variable {κ C : ℝ} {G L : ℂ → Finset Site → ℂ}

def refundAt (κ : ℝ) (W : Finset Site) : ℂ := ((κ:ℂ)^W.card)⁻¹

def launchValue (m : ℕ) (H : ℝ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (M : Finset Site) (G L : ℂ → Finset Site → ℂ) (W : Finset Site) (t : ℂ) :=
  short m H U t (read (G t)) 0 (Packet.root m M W) (remaining Z hH (seedRegister m M) W)
    (inserted (L t) W) (ℓ/4)

def kept (m : ℕ) (H : ℝ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (M : Finset Site) (G L : ℂ → Finset Site → ℂ) :=
  ∑ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone,
    (fun t : ℂ => t^W.card) * launchValue m H hH U ℓ Z M G L W

structure Program (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ)
    (Z : Tilt A) (M : Finset Site) (F : Test A)
    (G L : ℂ → Finset Site → ℂ) (w : ℕ → Finset Site → ℂ)
    (s κ C B c : ℝ) : Prop where
  nonneg : 0 ≤ H
  plain : Packet.Plain m H U N Z
  test : Reads Z.zone F
  start : ∀ t ∈ ball (0:ℂ) s, Input Z F t (G t) (L t)
  analytic : ∀ t ∈ ball (0:ℂ) s, ∀ X ⊆ Z.zone,
    AnalyticAt ℂ (fun z => G z X) t ∧ AnalyticAt ℂ (fun z => L z X) t
  legal : ∀ t ∈ ball (0:ℂ) s, Legal m H U N (read (G t)) t
  price : Packet.Prices m H U N w s C
  first : 0 < κ
  cost : exp 2 * κ ≤ C
  small : 2*capacity H*C*s ≤ 1
  budget : 2*capacity H*C*M.card ≤ B
  terminal : ∀ t ∈ ball (0:ℂ) s, ∃ d,
    End m H U N (read (G t)) t d c ∧
    ∀ W ∈ starts (grid Z.zone nonneg) (seedRegister m M) Z.zone,
      Final m H U t (read (G t)) w d B 0 (Packet.root m M W)
        (remaining Z nonneg (seedRegister m M) W) (inserted (L t) W) (refundAt κ W) N

omit [MeasurableSingletonClass A] in
theorem Program.nonzero (h : Program m H U N Z M F G L w s κ C B c)
    (geo : Geometry m H r u δ) (hc : 0 ≤ c) (ht : t ∈ ball (0:ℂ) s) :
    Z.partition t ≠ 0 := by
  obtain ⟨_,he,_⟩ := h.terminal t ht
  exact (h.start t ht).nonzero geo h.plain (h.legal t ht) hc he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
