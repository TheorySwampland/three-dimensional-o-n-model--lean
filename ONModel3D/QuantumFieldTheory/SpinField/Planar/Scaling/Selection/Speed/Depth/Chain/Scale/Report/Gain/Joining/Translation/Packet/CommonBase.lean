module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Location

/-! Only the actual common letter law in the central region is used. The trial may have arbitrary prices and readers outside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

structure CommonBase (T T' : Tilt A) (R : ℝ) (k : ℕ) (E : ℝ) : Prop where
  region : contains T.zone R
  region' : contains T'.zone R
  same : ∀ L, inside L R → ∀ x, entries T.base L x = entries T'.base L x
  error : 0 ≤ E
  perturb : ∀ x : Site, ‖x‖ ≤ R → ∀ a, ∀ i ≤ k+1, |jet (T.u x a) i - jet (T'.u x a) i| ≤ E

omit [Fintype A] [Nonempty A] in
theorem CommonBase.rows (h : CommonBase T T' R k E)
    (hd : T.Disk δ K) (hd' : T'.Disk δ K) (hz : Smooth T 0) (hz' : Smooth T' 0)
    (hw : inside W R) (hk : W.card ≤ k) (x : Site → A) :
    JetPair k E (polyCost k (cap k δ K) ^ k) (Packet.rows T W x) (Packet.rows T' W x) :=
  (JetPair.product W h.error fun i hi =>
    row_pair (a := x i) hd hd' hz hz' h.error (h.perturb i (hw i hi) (x i))).mono h.error
      (pow_le_pow_right₀ (poly_one k (le_max_left ..)) hk)

omit [Fintype A] [Nonempty A] in
theorem CommonBase.joint (h : CommonBase T T' R k E)
    (hd : T.Disk δ K) (hd' : T'.Disk δ K) (hz : Smooth T 0) (hz' : Smooth T' 0)
    (hw : inside W R) (hW : W.card ≤ k) (hv : inside V R) (hV : V.card ≤ k) (x : Site → A) :
    JetPair k E (baseCost k (cap k δ K))
      (Packet.rows T W x * Packet.rows T V x) (Packet.rows T' W x * Packet.rows T' V x) :=
  (h.rows hd hd' hz hz' hw hW x).mul (h.rows hd hd' hz hz' hv hV x) h.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
