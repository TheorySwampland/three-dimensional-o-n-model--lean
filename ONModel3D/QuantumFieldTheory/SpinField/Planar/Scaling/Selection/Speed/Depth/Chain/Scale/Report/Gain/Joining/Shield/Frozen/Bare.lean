module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Forest

/-! In the ordinary transfer the frozen set is empty, including at the last packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Slot (Mass)
open Turn.Draw (Marked Mark choices mem_choices Choice assemble)
open Acceleration.Cluster (Scheme site castMap)
open Acceleration.Register (Packet)
variable {q H δ : ℝ} {m a : ℕ} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (P : Mass F u →L[ℝ] Mass F u)

variable {x y : Bundle.Activity F u r} {f : Row F u r → ℝ}
    {k : Choice m H S T → Row F u r → ℝ}

theorem bare (hP : Stable P)
    (hl : ∀ X ∈ T, line q y X = ∑ i : ↥(choices m H S X),
      Turn.Draw.selected g η q (Bundle.duplicate F u r P x) i)
    (hT : Packet H T) (hf : Realized T f) (hk : ∀ c, Test (assemble c) (k c))
    (he : ∀ c w, f (rows g η P c (points η w)) = k c (points η w)) :
    f (line q y) = ∑ c : Choice m H S T, Turn.Draw.cost c * k c (line q x) := by
  refine transfer g η P (V := ∅) (f := fun _ => f) hP hl hT
    (fun _ => disjoint_empty_left _) ⟨?_,fun _ => hf⟩ ?_ he
  · intro y
    exact ⟨fun _ _ _ => rfl,fun _ _ h => (notMem_empty _ h).elim⟩
  simpa only [empty_union] using hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
