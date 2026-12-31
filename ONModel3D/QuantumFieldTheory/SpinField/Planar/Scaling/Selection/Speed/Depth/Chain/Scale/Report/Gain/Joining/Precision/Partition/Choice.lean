module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Update

/-! Evaluate a selected family and all compatible exterior
clusters. Each output receives the sum over its own admissible
input choices, including when that sum vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset Reference
open Acceleration.Register (Geometry title output lattice)
open Translation.Packet (Choice choices assemble attached packets Includes advance)
open Translation.Vacuum (available distant)
open Shield.Frontier.Letter (Mesh Register)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z : ℝ}
    {S P D V T : Finset (Finset Site)} {M : Finset Site}
    {R : Register Site} {v : ℕ → ℝ}

abbrev Region := Finset Site
abbrev Objects := Finset Region

variable {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]

abbrev Grouped (Q E F : Region → Type) [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]
    (V T : Objects) :=
  ContinuousMultilinearMap ℝ (fun X : ↥V => Q X.val → E X.val)
    (ContinuousMultilinearMap ℝ (fun Y : ↥T => F Y.val) ℝ)

abbrev Assembly (F : Region → Type) (m : ℕ) (H : ℝ) (S : Objects) :=
  ∀ Y, ↥(choices m H S Y) → F Y

def payment (d : ∀ X, Q X → E X) (X : Region) := Activity.size (d X)

def parent (p : Assembly F m H S) (Y : Region) := ∑ i, p Y i

def reading (M : Grouped Q E F V T) (d : ∀ X, Q X → E X) (p : Assembly F m H S) :=
  M (fun X => normalize (d X.val)) (fun Y => parent p Y.val)

theorem sum_reading (M : Grouped Q E F V T) (d : ∀ X, Q X → E X)
    (p : Assembly F m H S) :
    ∑ c : Choice m H S T, M (fun X => d X.val) (fun Y => p Y.val (c Y)) =
      (∏ X ∈ V, payment d X) * reading M d p := by
  rw [← (M (fun X => d X.val)).map_sum (fun Y : ↥T => p Y.val)]
  rw [extract M d,_root_.smul_apply,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
