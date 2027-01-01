module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.FirstOrder
import Mathlib.Tactic.Positivity

/-! Initial estimates are consequences of one common table, the disk and the scalar letter coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

theorem CommonBase.start [MeasurableSingletonClass A]
    (h : CommonBase T T' (central m N 1) k E) (g : Geometry m H r u δ)
    (hd : T.Disk η K) (hd' : T'.Disk η K) (hz : Smooth T 0) (hz' : Smooth T' 0)
    (hm : M ⊆ Translation.window n) (hf : Reads M F)
    (hr : extent m H k n ≤ central m N 1) :
    StartClose m H N k M T T' F (baseCost k (cap k η K)*E) := by
  intro hH W hW a ha D hD hs i hi
  have hw : inside W (central m N 1) :=
    fun x hx => (start_inside g hm hW (by omega : W.card ≤ k) x hx).trans hr
  have hu : inside M (central m N 1) :=
    fun x hx => (marks_inside g hm k x hx).trans hr
  have hc : (support D).card = size D := (mem_packets.mp hD).2.support_card
  exact h.raw hd hd' hz hz' hf hu hw (by omega) hs (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
