module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Initial

/-! The two domains agree on masked packets throughout their common central region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Packet (central inside contains radius fringe stride visible Guard)
open Precision.Count (Connected)
open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)

def Common (B : ℝ) (D D' : Finset (Finset Site)) :=
  ∀ X, Packet.inside X B → (X ∈ D ↔ X ∈ D')

theorem Common.packet (h : Common B D D') (ht : Packet.inside (support T) B) :
    T ⊆ D ↔ T ⊆ D' :=
  ⟨fun hs X hx => (h X fun _ hi => ht _ (subset_support hx hi)).mp (hs hx),
    fun hs X hx => (h X fun _ hi => ht _ (subset_support hx hi)).mpr (hs hx)⟩

theorem next_common (hn : 0 < n)
    (h : Guard m H N k B U (j+1) n) (h' : Guard m H N k B U' (j+1) n) :
    Common (Packet.central m N (j+1)) (remainder m H U j M v) (remainder m H U' j M v) := by
  intro X hx
  have hz := hx.subset (h.2.2.2 (j+1) le_rfl (by omega)).1
  have hz' := hx.subset (h'.2.2.2 (j+1) le_rfl (by omega)).1
  simp only [remainder,distant,labels,pieces,mem_filter,mem_powerset,hz,hz']

variable {A : Type} [MeasurableSpace A] {Z Z' : Tilt A}

theorem start_common (hH : 0 ≤ H) (h : Packet.contains Z.zone B) (h' : Packet.contains Z'.zone B) :
    Common B (remaining Z hH (seedRegister m M) W) (remaining Z' hH (seedRegister m M) W) := by
  intro X hx
  simp only [remaining,pieces,mem_filter,mem_powerset]
  refine and_congr_left' ⟨fun hs x he => (Packet.remote_iff hH).mpr
    ⟨h' x (hx x he),((Packet.remote_iff hH).mp (hs he)).2⟩,
    fun hs x he => (Packet.remote_iff hH).mpr ⟨h x (hx x he),((Packet.remote_iff hH).mp (hs he)).2⟩⟩

theorem central_assembly (g : Geometry m H r u δ) (hj : j < N/2)
    (ht : Packet.inside (support T) (Packet.central m N (j+1))) (w : Draw.Choice m H S T) :
    Packet.inside (support (Draw.assemble w)) (Packet.central m N j) := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  obtain ⟨Y,hY⟩ := Draw.mem_assemble.mp hX
  have hy : Packet.inside (Draw.output m (w Y).val.2) (Packet.central m N (j+1)) := by
    rw [Draw.output_choice]
    exact fun _ he => ht _ (subset_support Y.property he)
  exact Draw.contained_choice g (Draw.mem_choices.mp (w Y).property).2.1.1 hj hy
    x (subset_support hY hx)

theorem central_union (h : Packet.inside (support T) B) (h' : Packet.inside (support V) B) :
    Packet.inside (support (T ∪ V)) B := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact (mem_union.mp hX).elim (fun hX => h _ (subset_support hX hx))
    (fun hX => h' _ (subset_support hX hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
