module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Count

/-! The occupied support of a retained marking is charged against its Taylor degree only once. -/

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

variable {d : ℕ}

def Silent (H : ℝ) (D : Finset (Finset Site)) (z : Reading) (i d : ℕ) :=
  ∀ T ∈ packets H D, i < d + size T → z T = 0

theorem Silent.child (h : Silent H D z i d) (g : Geometry m H r u δ)
    (hv : v ∈ branches m H S M) :
    Silent H (distant (lattice H) P (M ∪ Draw.output m v.2))
      (childSum m H S D z v) i (d+size v.1) := by
  intro T ht hi
  rw [childSum]
  refine sum_eq_zero fun w _ => ?_
  have hs := Average.choice_degree g (branch hv) ht w
  have he := assembled g (branch hv) ht w
  rw [mask]
  split
  · rw [h _ (mem_packets.mpr ⟨by assumption,he⟩) (by omega),mul_zero]
  rw [mul_zero]

theorem Silent.value (h : Silent H D z i d) (g : Geometry m H r u δ)
    (hd : i < d) (U : ℕ → Finset Site) (M : Finset Site) (j n : ℕ) :
    sectionSum m H U j M D z n = 0 := by
  induction n generalizing j M D z d with
  | zero => exact h ∅ (Packet.empty_packet ..) (by omega)
  | succ n ih =>
    rw [sectionSum]
    refine sum_eq_zero fun v hv => mul_eq_zero_of_right _ ?_
    apply ih
    · exact h.child g hv
    · omega

theorem Silent.reduce (h : Silent H D z i d) (g : Geometry m H r u δ)
    (U : ℕ → Finset Site) (M : Finset Site) (j n : ℕ) :
    sectionSum m H U j M D z (n+1) =
    ∑ v ∈ active m H (labels H U (j+1)) M (i-d),
      (Draw.price v.1:ℂ) * sectionSum m H U (j+1) (nextMark m M v)
        (remainder m H U (j+1) M v) (childSum m H (labels H U (j+1)) D z v) n := by
  rw [sectionSum,active]
  symm
  refine sum_subset (filter_subset ..) fun v hv hn => ?_
  have hi : i-d < size v.1 := lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨hv,hle⟩)
  exact mul_eq_zero_of_right _ ((h.child (P := labels H U (j+1+1)) g hv).value g
    (by omega) U _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
