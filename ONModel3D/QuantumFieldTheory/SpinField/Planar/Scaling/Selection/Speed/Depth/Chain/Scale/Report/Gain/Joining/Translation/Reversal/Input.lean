module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Rise

/-! Agreement of two complete real-price tables with their reversed readings. Individual bare weights are never identified with reverse operations. -/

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

structure Input (Z : Tilt A) (F : Test A) (t : ℂ) (g f : Finset Site → ℂ) : Prop where
  empty : g ∅ = 1
  denominator : Z.partition t = evaluate t g Z.zone
  numerator : Vacuum.average Z (Attach.marked Z F * Attach.sheet Z t Z.zone) =
    evaluate t f Z.zone

omit [MeasurableSingletonClass A] in
theorem Input.partition_eq (h : Input Z F t g f) (hH : 0 ≤ H) :
    Z.partition t = Packet.total H (pieces (lattice H) Z.zone) (Packet.restore t (read g)) :=
  h.denominator.trans (all hH t _ _)

theorem Input.mean_eq (h : Input Z F t g f) (hH : 0 ≤ H) (hf : Reads Z.zone F)
    (R : Register Site) :
    Z.mean ∅ F t = ∑ W ∈ starts (grid Z.zone hH) R Z.zone, t^W.card *
      Packet.value H (pieces (lattice H) Z.zone) (remaining Z hH R W)
        (Packet.restore t (read g)) (Packet.restore t (inserted f W)) := by
  rw [Attach.observe_eq _ _ hf,Attach.observe,h.numerator,h.partition_eq hH,organize hH Z R,
    sum_div]
  exact sum_congr rfl fun _ _ => mul_div_assoc ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
