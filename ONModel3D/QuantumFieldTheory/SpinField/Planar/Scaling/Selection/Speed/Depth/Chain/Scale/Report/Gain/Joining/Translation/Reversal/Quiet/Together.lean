module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Located

/-! Combine old-leg restrictions and bulk restrictions on the same endpoint without a common neighboring collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark valid)
open scoped Classical
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}
open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (Setup result)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)
variable {hv : X ⊆ V} {hw : X ⊆ W}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}
    {T : Tuning κ} {c t : ℝ} {l : ℕ}
open Activation.Record (Inside)
open Calibration.Parent.Seed
variable {P : Bare F u r V η θ B} {Q : Bare F u r W η θ B}

def Together (I Z : Type) (hv : X ⊆ V) (hw : X ⊆ W)
    (P : Bare F u r V η θ B) (Q : Bare F u r W η θ B) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j (w : State I Z F u r X) (l : Label I Z)
    (f : Table.Map (State I Z F u r V)), Inside tracked X f →
    N.eval _ (lift l (P.visit a j (nest hv w).2)) f =
      N.eval _ (lift l (Q.visit a j (nest hw w).2))
        (restrictTest W (N.pre (nest hv) (measurable_nest hv) f))

theorem Across.together (h : Across hv hw P Q) : Together I Z hv hw P Q :=
  fun _ ha hd j w l _ hf => h.visit ha hd j w l hf

theorem Retains.together (h : Retains hv hw P Q) :
    Together I Z hv hw P.quiet Q.quiet :=
  fun a _ _ j w l f _ => h.visit a j w l f

theorem Together.add {P' : Bare F u r V η θ C} {Q' : Bare F u r W η θ C}
    (h : Together I Z hv hw P Q) (h' : Together I Z hv hw P' Q') :
    Together I Z hv hw (P.add P') (Q.add Q') := by
  intro a ha hd i w l f hf
  have he := h a ha hd i w l f hf
  have he' := h' a ha hd i w l f hf
  simp only [Bare.visit,Bare.add,map_add,_root_.add_apply] at he he' ⊢
  rw [he,he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
