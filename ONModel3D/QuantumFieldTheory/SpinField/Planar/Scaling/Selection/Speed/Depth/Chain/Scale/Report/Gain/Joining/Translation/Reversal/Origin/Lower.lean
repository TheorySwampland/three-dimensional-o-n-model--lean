module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Idle

/-! Lowering the whole passive product agrees exactly with weakening each one of its original letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Function Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested Separate)
open Scaling.Selection.Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Slot (Mass)
open Support (Space Fiber Layout toSingle)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X : Finset Site}
    {η θ : Wide} {n : ℕ} (L : Layout F u v r s (fun _ : Fin n => {0}) X)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

theorem lower_product (hw : η.val ≤ θ.val) (z : Fin n → Mass F u) :
    Start.drop F v s X hw (L.product θ hA hu (toSingle r ∘ z)) =
      L.product η hA hu (toSingle r ∘ (reprice (le_refl u) hw ∘ z)) := by
  refine N.ext fun f => ?_
  let T := (N.eval (Fiber F v s X)).flip f
  have ht : Tested T := ⟨f,fun _ => rfl⟩
  refine separate_eq θ (idle_separate L hA hu θ (Precision.Seed.Bare.Rooted.tested_drop hw ht))
    (separate_reprice hw (idle_separate L hA hu η ht)) (fun x => ?_) z
  have he : reprice (le_refl u) hw ∘ (Slot.point θ ∘ x) = Slot.point η ∘ x :=
    funext fun i => reprice_point (le_refl u) hw (x i)
  rw [he,ContinuousLinearMap.comp_apply]
  simp only [Function.comp_def,Turn.single_point]
  rw [Layout.product_point,Layout.product_point,Start.drop_point]

open Precision.Raise (idle)
variable {H δ : ℝ} {m : ℕ}

theorem lower_idle (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ)
    {A : Type} (hw : η.val ≤ θ.val) (U : A → Mass F u) (Y : Finset Site)
    (x : Fin Y.card → A) :
    Start.drop F (r*u) r Y hw (idle g θ l.small l.lattice U Y x) =
      idle g η l.small l.lattice (reprice (le_refl u) hw ∘ U) Y x :=
  lower_product (Precision.Raise.ordinary g l.small l.lattice Y) g.protect g.small hw (U ∘ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
