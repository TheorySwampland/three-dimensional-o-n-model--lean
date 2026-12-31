module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Terminal

/-! Every certified private step supplies an endpoint comparison.
The bound also applies to a grouped initial letter before iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

open Recovery.Layer.Band.Tree (combine group grid index_iff)
open History (Stage)
open scoped RealInnerProductSpace

variable {U : Type} [Fintype U] {K : Word A m → Law U} {b : U → B}
    {H : Word A m → Law B} {l : List (Stage (Word A m × U))}

theorem Adjoint.endpoints {z : Site} (hy : Adjoint H V Y) (hr : Tile.Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hs : ∀ {w n N : ℕ} (hn : n ≤ N), 2*w+32 ≤ n →
      Balance.Shield (historyLaw hp K N) (b ∘ Prod.snd) w (box_subset hn) (C*exp (-(c*n))))
    (hz : z ∈ box m) : Endpoints hp hq V Y c C z := by
  intro N
  exact ⟨Word A m × U,inferInstance,combine N m,historyLaw hp K N,b ∘ Prod.snd,ungroup,
    (Nat.le_add_left N m).trans (child_room m N),ungroup_image hp K N,
    reports hr hK N,hy.recorded hp hq hK N,
    fun _ h => move_inside hz ((Nat.add_le_add_left h m).trans (child_room m N)),
    fun _ _ => ungroup_local hz,fun hn hw => hs hn hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
