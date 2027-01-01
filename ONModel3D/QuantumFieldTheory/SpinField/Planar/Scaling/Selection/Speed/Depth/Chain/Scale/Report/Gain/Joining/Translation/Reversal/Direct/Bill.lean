module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Execute

/-! One attachment bill uses the direct marked and ordinary transfers on the same support, with no intermediate divisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct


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

structure Bill (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (M : Finset Site) (t : ℂ) (g f : Finset Site → ℂ) (w : ℕ → Finset Site → ℂ)
    (κ v B y : ℝ) : Prop where
  nonneg : 0 ≤ H
  plain : Packet.Plain m H U N Z
  empty : g ∅ = 1
  price : Packet.Tariff m H U (N+1) (Packet.fixed w) t v
  first : 0 < κ
  cost : exp 2 * κ * ‖t‖ ≤ v
  terminal : ∃ d c, y ≤ exp (c*N) ∧ End m H U N (read g) t d c ∧
    ∀ W ∈ starts (grid Z.zone nonneg) (seedRegister m M) Z.zone,
      Final m H U t w d B 0 (Packet.root m M W)
        (remaining Z nonneg (seedRegister m M) W) (inserted f W) (refundAt κ W) N

variable (h : Bill m H U N Z M t g f w κ v B y)

include h

omit [Fintype A] [Nonempty A] in
theorem Bill.positive : 0 ≤ v :=
  (mul_nonneg (mul_pos (Real.exp_pos _) h.first).le (norm_nonneg _)).trans h.cost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
