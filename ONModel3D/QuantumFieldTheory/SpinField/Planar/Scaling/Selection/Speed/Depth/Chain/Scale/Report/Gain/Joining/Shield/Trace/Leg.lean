module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Kernel

/-! Compare arbitrary tests on the same leg of the common graph, including legs charged to a neighboring cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (cell cell_inside leg)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {hv : X ⊆ V} {hw : X ⊆ W}

open scoped NNReal

variable {m : ℕ} {t : ℝ} {s : ℝ≥0}
    (hp : 0 < F.protect) (hr : 0 < r) (cv : Collar u r X V) (cw : Collar u r X W)

variable {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}

def Overlap (hv : X ⊆ V) (hw : X ⊆ W)
    (f : Table.Map (Site × Fiber F u r V)) (g : Table.Map (Site × Fiber F u r W)) : Prop :=
  ∀ x ∈ V, x ∈ W → ∀ w, f (x,enlarge hv w) = g (x,enlarge hw w)

theorem Relates.overlap (he : Relates hv hw f g) : Overlap hv hw f g := by
  intro x hx hy w
  by_cases hh : x ∈ X
  · exact he.same x hh w
  rw [he.left x hx hh,he.right x hy hh]

def Aligned (hv : X ⊆ V) (hw : X ⊆ W)
    (P : Bare F u r V η θ B) (Q : Bare F u r W η θ B) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (w : Fiber F u r X)
    f g, Overlap hv hw f g →
      N.eval _ (P.run a i (enlarge hv w)) f = N.eval _ (Q.run a i (enlarge hw w)) g

theorem Aligned.across {P : Bare F u r V η θ B} {Q : Bare F u r W η θ B}
    (h : Aligned hv hw P Q) : Across hv hw P Q :=
  fun a ha hd i w f g he => h a ha hd i w f g he.overlap

theorem Overlap.at_site (he : Overlap hv hw f g) {x y : Site} (hx : x ∈ V) (hy : y ∈ W)
    (hxy : x = y) (w : Fiber F u r X) : f (x,enlarge hv w) = g (y,enlarge hw w) := by
  subst y
  exact he x hx hy w

theorem Overlap.test (he : Overlap hv hw f g) {x y : Site} (hx : x ∈ V) (hy : y ∈ W)
    (hxy : x = y) (a : Wide) (v : Flow.Family) (hv' : Carrier F u r X v) :
    Slot.price F a.val v * Shell.test f x v = Slot.price F a.val v * Shell.test g y v := by
  rw [Shell.test_eq f _ (hv'.enlarge le_rfl hv),Shell.test_eq g _ (hv'.enlarge le_rfl hw)]
  exact congrArg (Slot.price F a.val v * ·) (he.at_site hx hy hxy ⟨v,hv'⟩)

include hp hr cv cw in
theorem leg_eq (hv : X ⊆ V) (hw : X ⊆ W) (w : Fiber F u r X) (hm : IsPoint w.val m) :
    Shell.mark m (enlarge hv w) = Shell.mark m (enlarge hw w) := by
  let i : Fin w.val.1 := ⟨m,hm.1⟩
  have he : leg w.val m = w.val.2 i := slot_eq w.val i 0
  simp only [Shell.mark,enlarge,he]
  exact cell_same hp hr hv hw cv cw w i

include hp hr cv cw in
theorem mark_eq (hv : X ⊆ V) (hw : X ⊆ W) (w : Fiber F u r X) (hm : IsMark w.val m) :
    Seam.mark m (enlarge hv w) = Seam.mark m (enlarge hw w) := by
  obtain ⟨i,hi⟩ := slot_index hm
  simp only [Seam.mark,enlarge,hi]
  exact cell_same hp hr hv hw cv cw w i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
