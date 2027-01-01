module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Real

/-! Extract one independent registration weight from every occupied component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets packets_eq)
open Translation.Vacuum (distant)
open Precision.Partition (Region Objects Grouped payment extract normalize value)
open scoped Classical

variable {m : ℕ} {H r u δ z : ℝ}
    {S P D V T : Objects} {M : Region}
    {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]


abbrev Assembly (F : Region → Type) (m : ℕ) (H : ℝ) (S : Objects) :=
  ∀ Y, ↥(choices m H S Y) → F Y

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


def priced (p : Assembly F m H S) : Assembly F m H S :=
  fun Y i => price i.val.1 • p Y i

theorem charge_choice (b : Grouped Q E F V T) (d : ∀ X, Q X → E X)
    (p : Assembly F m H S) (c : Choice m H S T) :
    b (fun X => d X.val) (fun Y => priced p Y.val (c Y)) =
      cost c * b (fun X => d X.val) (fun Y => p Y.val (c Y)) := by
  unfold priced
  rw [(b (fun X => d X.val)).map_smul_univ
    (fun Y => price (c Y).val.1) (fun Y => p Y.val (c Y)),smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
