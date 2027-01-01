module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Reduction

/-! At fixed centers, scaling the input family and scaling the
placement give identical ordered diagrams, with no permutation. -/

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

theorem reduced_layout (hc : T.center = L.center)
    (hs : ∀ j, T.scale j = L.scale j * scale F k) (x : Fin n → Slot.Local F u) :
    T.assemble x = L.assemble (reduced h k ∘ x) := by
  apply Subtype.ext
  refine congrArg Letter.Period.Magnetic.Placement.stack (funext fun j => ?_)
  rw [Letter.Period.Magnetic.Placement.Layout.families,
    Letter.Period.Magnetic.Placement.Layout.families,hc,hs]
  change place _ _ _ = place _ _ (Slot.shrinkBy (scale F k) _)
  rw [Letter.Period.Magnetic.Placement.place,Letter.Period.Magnetic.Placement.place,Mark.scale_scale]

theorem reduced_product (hc : T.center = L.center)
    (hs : ∀ j, T.scale j = L.scale j * scale F k) (X : Fin n → Mass F u) :
    T.product θ h.fit.one h.upper X =
      L.product θ h.fit.one h.upper (shrink h k ∘ X) := by
  apply N.ext
  intro t
  refine separate_eq θ (product_normal T θ h.fit.one h.upper t) (reduced_test h k L t) ?_ X
  intro x
  simp only [Function.comp_def,shrink_point,Letter.Period.Magnetic.Placement.Layout.product_point]
  rw [reduced_layout h k L T hc hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
