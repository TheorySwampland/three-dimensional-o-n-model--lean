module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Price

/-! For a layout with different input and output apertures, decreasing the price commutes with taking the complete private product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Grading mesh_pos)
open Network.Flow.Slot (scale Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open Acceleration.Support (Space toSingle)
open Acceleration.Start (includeCell drop)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ) (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect)
    (θ : Wide) (Y : A → Mass F u)
local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 850000

open Function
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial (product_tested Separate)

variable {θ} {η : Wide} (hw : η.val ≤ θ.val)

theorem lower_layout (P : Layout F u v n) (Y : Fin n → Mass F u) :
    reprice (le_refl v) hw (P.product θ hp hu Y) =
      P.product η hp hu (reprice (le_refl u) hw ∘ Y) := by
  let R := reprice (F := F) (le_refl u) hw
  refine N.ext fun T => ?_
  let f := fun X => N.eval _ (reprice (le_refl v) hw (P.product θ hp hu X)) T
  let z := fun X => N.eval _ (P.product η hp hu (R ∘ X)) T
  have hl : Separate f := by
    obtain ⟨U,hU⟩ := reprice_tested (le_refl v) hw T
    intro X i
    simp only [f,hU]
    exact product_tested P θ hp hu X i U
  have hr : Separate z := by
    intro X i
    have he (a : Mass F u) : R ∘ update X i a = update (R ∘ X) i (R a) := by
      funext j
      by_cases e : j = i <;> simp [e]
    obtain ⟨U,hU⟩ := product_tested P η hp hu (R ∘ X) i T
    obtain ⟨V,hV⟩ := reprice_tested (le_refl u) hw U
    exact ⟨V,fun a => by dsimp only [z]; rw [he]; exact (hU _).trans (hV a)⟩
  refine separate_eq θ hl hr ?_ Y
  intro x
  have he : R ∘ (Slot.point θ ∘ x) = Slot.point η ∘ x :=
    funext fun i => reprice_point (le_refl u) hw (x i)
  dsimp only [f,z]
  rw [he]
  simp only [Function.comp_def]
  rw [P.product_point,P.product_point,reprice_point]
  rfl

theorem drop_local (s : ℝ) (x : Mass F v) :
    Acceleration.Start.drop F v s {0} hw (toSingle s x) =
      toSingle s (reprice (le_refl v) hw x) := by
  refine N.ext fun T => ?_
  rw [Acceleration.Start.drop,N.eval_push,toSingle,N.eval_reindex,N.eval_reindex,
    reprice,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  have hd : Acceleration.Start.damp F (θ.val-η.val) w.val =
      Letter.Period.Magnetic.Recovery.ratio η θ w := by
    rw [Letter.Period.Magnetic.Recovery.ratio,eq_div_iff (Slot.price_pos ..).ne',mul_comm,
      Acceleration.Start.price_damp,sub_sub_cancel]
  change Acceleration.Start.damp F (θ.val-η.val) w.val * _ = _
  rw [hd]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
