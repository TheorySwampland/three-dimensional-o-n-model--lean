module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert

/-! The quotient for grid errors uses exactly the real coordinates of all legal exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open UniqueCFT.Rigidity.Arc (Jet)
open Recovery.Local.Point (pointMap pointMap_apply)

abbrev Receiver (n : ℕ) (F : Network.Flow.Frame κ) (u : ℝ) :=
  {O : Family // Exterior F u O} × Module.Dual ℝ (Jet ℂ n)

def listen (Q : Probes n F u) (i : Receiver n F u) : Values n (Mass F u) →L[ℝ] ℝ :=
  Recovery.probe (Q i.1.val) i.2

theorem listen_kernel (Q : Probes n F u) : unseen (listen Q) = kernel Q := by
  ext x
  rw [mem_unseen]
  simp only [kernel,Submodule.mem_iInf]
  exact ⟨fun h O hO L => h (⟨O,hO⟩,L),fun h i => h _ i.1.property i.2⟩

theorem listen_eq (Q : Probes n F u) {x y : Values n (Mass F u)}
    (h : x-y ∈ kernel Q) (i : Receiver n F u) :
    listen Q i x = listen Q i y := by
  rw [← listen_kernel,mem_unseen] at h
  exact sub_eq_zero.mp ((map_sub (listen Q i) x y).symm.trans (h i))

variable {η : Wide} {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}

theorem Clearance.move (h : Window F q u k S a) (hc : Clearance h)
    (p : Full.Chart η P R) (g : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (W : Fin k → Values n (Mass F q)) (y : S) {X Y : Values n (Mass F q)}
    (ht : ∀ O, Mark.Book.Remote F O → pair (P O) X = pair (P O) Y)
    (i : Receiver n F u) :
    listen Q i (pointMap h η hA hq W y X) =
      listen Q i (pointMap h η hA hq W y Y) := by
  rw [pointMap_apply,pointMap_apply]
  refine listen_eq Q (Full.insert_remote p g hr (h.layout y) hA hq 0
    (U := Fin.cons X W) (V := Fin.cons Y W) ?_ ?_ ht) i
  · intro l hl
    cases l using Fin.cases with
    | zero => exact (hl rfl).elim
    | succ j => rfl
  exact ⟨hc.inside y,fun j hj => hc.apart y j hj.symm⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
