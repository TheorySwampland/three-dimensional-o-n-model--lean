module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Contact

/-! Test old-leg changes without using the reporting site. A common carrier is enough, even along the boundary of the domain. -/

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

def Ignore (hv : X ⊆ V) (hw : X ⊆ W) (f : Table.Map (Site × Fiber F u r V))
    (g : Table.Map (Site × Fiber F u r W)) :=
  ∀ x y : Site, ∀ w : Fiber F u r X, f (x,enlarge hv w) = g (y,enlarge hw w)

def Retains (hv : X ⊆ V) (hw : X ⊆ W)
    (P : Bare F u r V η θ B) (Q : Bare F u r W η θ B) : Prop :=
  ∀ a i (w : Fiber F u r X) f g, Ignore hv hw f g →
    N.eval _ (P.run a i (enlarge hv w)) f = N.eval _ (Q.run a i (enlarge hw w)) g

theorem Retains.add {P : Bare F u r V η θ B} {Q : Bare F u r W η θ B}
    {P' : Bare F u r V η θ C} {Q' : Bare F u r W η θ C}
    (h : Retains hv hw P Q) (h' : Retains hv hw P' Q') :
    Retains hv hw (P.add P') (Q.add Q') := by
  intro a i w f g he
  simp only [Bare.add,map_add,_root_.add_apply,h a i w f g he,h' a i w f g he]

theorem Ignore.test (he : Ignore hv hw f g) (x y : Site) (a : Wide)
    (v : Flow.Family) (hv' : Carrier F u r X v) :
    Slot.price F a.val v * Shell.test f x v = Slot.price F a.val v * Shell.test g y v := by
  rw [Shell.test_eq f _ (hv'.enlarge le_rfl hv),Shell.test_eq g _ (hv'.enlarge le_rfl hw)]
  exact congrArg (Slot.price F a.val v * ·) (he x y ⟨v,hv'⟩)

theorem Ignore.discount (he : Ignore hv hw f g) (hc : 1 ≤ c) (n : ℕ) :
    Ignore hv hw (testAt hc n f) (testAt hc n g) := by
  intro x y w
  rw [testAt_apply,testAt_apply,he x y w]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
