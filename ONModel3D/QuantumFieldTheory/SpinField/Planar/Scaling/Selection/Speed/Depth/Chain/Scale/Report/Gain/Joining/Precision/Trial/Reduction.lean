module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink

/-! A product with every input shrunk by the same amount
remains separately tested in the unscaled masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Window (shrink reduced shrink_point shrink_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Placement (place)
open Function (update update_self update_of_ne)
variable {γ : ℝ} {θ : Wide} (h : Slot.Room F u θ γ) (k : ℕ)
    (L T : Layout F u v n)

theorem shrink_update (Y : Fin n → Mass F u) (j : Fin n) (M : Mass F u) :
    shrink h k ∘ Function.update Y j M =
      Function.update (shrink h k ∘ Y) j (shrink h k M) := by
  funext i
  by_cases he : i = j <;> simp [he]

theorem reduced_test (t : Table.Map (Slot.Local F v)) :
    Separate (F := F) (u := u) (n := n) (fun X : Fin n → Mass F u =>
      N.eval _ (L.product θ h.fit.one h.upper (shrink h k ∘ X)) t) := by
  intro Y j
  obtain ⟨P,hP⟩ := product_tested L θ h.fit.one h.upper (shrink h k ∘ Y) j t
  obtain ⟨U,hU⟩ := shrink_tested h k P
  refine ⟨U,fun M => ?_⟩
  simp only [shrink_update]
  exact (hP _).trans (hU M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
