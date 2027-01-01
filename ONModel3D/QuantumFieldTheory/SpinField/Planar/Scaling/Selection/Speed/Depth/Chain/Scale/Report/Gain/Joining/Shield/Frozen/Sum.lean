module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Mark

/-! Apply the finite marked layer to a tested observation, paying the independent choice probability once. -/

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

open Translation.Reversal.Direct (merged tensor_cost)

theorem contribution_line (x : Bundle.Activity F u r) (i : ↥(choices m H S X)) :
    contribution g η P i (line q x) = merged g η q (Bundle.duplicate F u r P x) i := by
  simp only [contribution,merged,product_line]

variable {x y : Bundle.Activity F u r} {f : Row F u r → Row F u r → ℝ}
    {k : Choice m H S T → Row F u r → ℝ}

theorem transfer (hP : Stable P)
    (hl : ∀ X ∈ T, line q y X = ∑ i : ↥(choices m H S X),
      Turn.Draw.selected g η q (Bundle.duplicate F u r P x) i)
    (hT : Packet H T) (hV : ∀ c : Choice m H S T, Disjoint V (assemble c))
    (hf : Pair V T f) (hk : ∀ c, Test (V ∪ assemble c) (k c))
    (he : ∀ c w, f (points η w) (rows g η P c (points η w)) = k c (points η w)) :
    f (line q x) (line q y) =
      ∑ c : Choice m H S T, Turn.Draw.cost c * k c (line q x) := by
  obtain ⟨e,A,_,ha⟩ := hf.moving (line q x)
  rw [ha,show (fun i => line q y (e i).val) = _ from
    funext (fun i => hl _ (e i).property),tensor_cost g η q _ S e A]
  refine sum_congr rfl fun c _ => congrArg (Turn.Draw.cost c * ·) ?_
  rw [← hf.on_row g η P hP hT c (hV c) (hk c) (he c),ha]
  exact congrArg A (funext fun i => by rw [rows_apply,contribution_line])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
