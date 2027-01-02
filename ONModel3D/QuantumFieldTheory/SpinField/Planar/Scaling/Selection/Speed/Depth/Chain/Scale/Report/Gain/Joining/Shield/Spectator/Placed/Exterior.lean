module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Component

/-! Print the scaled color components of one compact observer inside the chart. Every point of the integrated polynomial avoids all charged mother cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Precision
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Good Polynomial channels)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (encoded integrate block)
open Network.Flow.Slot (Local Mass price price_pos)
open Recovery.Strong.Magnetic (Window info)
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Metric (closedBall)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {O : Set (Point 2)}
    {k n m ℓ : ℕ} {Δ : ℝ} {f : Window O}
    {g : Letter.Period.Magnetic.Initial.Layout F (3/8) (1/4)}

def part (f : Window O) (c : Fin n → Fin 2) : Block :=
  ⟨n,c,fun i => channels f.val (c i)⟩

theorem compact (f : Window O) (c : Fin n → Fin 2) : (part f c).compact :=
  fun i => hasCompactSupport_projectTest f.property.1 (c i)

theorem support (f : Window O) (c : Fin n → Fin 2) (i : Fin (part f c).n) :
    tsupport ⇑((part f c).f i) ⊆ O :=
  (tsupport_projectTest_subset (N := 2) (c i) f.val).trans f.property.2

namespace Span

variable (h : Covers f V Δ k g)

def Covers.print (c : Fin n → Fin 2) : Polynomial (1/4) :=
  ⟨n,c,Probe.channel Δ k f.val,fun j x hx => mem_closedBall_zero_iff.mpr (h j x hx).1⟩

theorem Covers.block (c : Fin n → Fin 2) :
    Letter.Period.Magnetic.Initial.Window.block (h.print c) =
      (part f c).place Δ (Recovery.Letter.Bump.mesh k) 0 := rfl

theorem Covers.value (c : Fin n → Fin 2) (ω : Field 2) :
    (h.print c).value ω = Probe.part f.val c (D Δ k ω) := by
  change (∏ i, ω (componentTest (c i) (Probe.channel Δ k f.val (c i)))) = _
  exact prod_congr rfl fun _ _ => Probe.channel_value ..

theorem Covers.inside (c : Fin n → Fin 2) : In g (h.print c) (region V F k) := by
  intro x hx hn
  rw [g.diagram_val _ hx]
  intro i z hz
  change (Recovery.Letter.Bump.mesh k).val/2 + F.protect * (g.unitAt x i).val ≤
    ‖x i - (Recovery.Letter.Bump.mesh k).val • embed z‖
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (g.le_fraction hx i)
    (zero_le_one.trans g.protect))).trans
    ((h (c i) (x i) (subset_tsupport _ (hn i))).2 z hz)

end Span

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
