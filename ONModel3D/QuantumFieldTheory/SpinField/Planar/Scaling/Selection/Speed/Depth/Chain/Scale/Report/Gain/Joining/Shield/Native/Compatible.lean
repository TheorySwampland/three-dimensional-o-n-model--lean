module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Choice

/-! The complete stopped history satisfies the physical change of row with one fixed initial measure. No normalization is recomputed between rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N : ℕ} {L : Finset SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

open Network.Eliminate (low)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {X₀ : Calibration.High.Supply κ Q Δ p₀ d u η}
    (g₀ : Scheme X₀.F u r H δ m a)
    {x : Table.Map X₀.F.Tone} {y : Stack.Tape}
    (hw : (width m:ℝ) = X₀.F.ratio.val^(a+n))

variable (hs : Joint.Sockets X₀ x) (hv : Stack.Matches X₀.F η y (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width x) η.width))
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width x) η.width))

theorem fresh (hr : Route m H U M₀ j M L) (hj : j < k) :
    Fresh (slots M₀ L) k := by
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact (lt_of_le_of_lt (Nat.zero_le _) hj).ne
  exact ((hr.valid i hi).1.trans_lt hj).ne

include hw hs hv hV

theorem compatible (U : ℕ → Finset Site) (N : ℕ) (z : Space X₀.F u r M₀) :
    Compatible g₀ η (X₀.arc n x) U M₀ N (experiment g₀ η N y z) := by
  intro j hj M L hr d hd ha T ht c p w
  have hD := (mem_packets.mp (Fair.branch_packet hd)).2
  have hp := route g₀ (hr.step hd ha)
  have h₁ := enlarge g₀ (route g₀ hr) (mem_packets.mpr ⟨ha,hD⟩)
  have h₂ := enlarge g₀ hp ht
  have h₃ := enlarge g₀ (route g₀ hr) (Direct.allowed g₀.geometry hd ha ht c)
  have hn : (start M₀).1 ≠ j+1 := (Nat.succ_pos _).ne
  have hn' : (start M₀).1 ≠ j+2 := (Nat.succ_pos _).ne
  unfold experiment
  erw [← put_old _ _ _ _ _ hn',← put_old _ _ _ _ _ hn]
  simp only [append_slots] at h₁ h₂ h₃ hp ⊢
  rw [full_eq g₀ hv hV h₂ hj,full_eq g₀ hv hV h₃ hj.le]
  exact on_record g₀ hw hs hv hV c h₁ h₂ h₃ hp (fresh hr (Nat.lt_succ_self j))
    (fresh hr (by omega)) hD ht (mem_packets.mp (Direct.allowed g₀.geometry hd ha ht c)).2
    (update (atoms η p) (start M₀) z) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
