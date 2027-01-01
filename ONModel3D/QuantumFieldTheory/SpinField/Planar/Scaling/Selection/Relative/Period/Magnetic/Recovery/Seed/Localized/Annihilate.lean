module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Lift
import Mathlib.Tactic.Linarith

/-! A graph jet killed by all remote observations remains invisible with any satellite inputs. Thus the approximating functionals annihilate the very same kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Full (Chart)
open Placement (empty)
variable {P : Probes n F q} {R : Family → Jet ℂ n}
    (g : Chart η P R) (hr : Initial.Place.Invariant F R)
    (h : Plan F q x j l) (hA : 1 ≤ F.protect)

include g hr in
theorem Plan.annihilate (U : Fin k → Values n (Mass F q))
    (v : Values n (Mass F q)) (hv : ∀ O, Book.Remote F O → pair (P O) v = 0) :
    pair (P empty) (multiply n ((h.layout 0 ∅).product η hA h.upper)
      (Fin.cons v U)) = 0 := by
  let B := (h.layout 0 ∅).product η hA h.upper
  have he : multiply n B (Fin.cons 0 U) = 0 := by
    rw [← lift_apply]
    exact (lift n B).map_coord_zero 0 rfl
  have : Nonempty (Slot.Local F q) := ⟨Initial.Place.blank F q⟩
  have hz (O) : pair (P O) 0 = 0 := by simp [pair,evaluate]
  refine Eq.trans ?_ ((congrArg (pair (P empty)) he).trans (hz _))
  refine Full.mixed 0 _ _ _ _ _ (Full.points F q η)
    (Full.rows g empty (h.layout 0 ∅) hA h.upper)
    (Full.rows g empty (h.layout 0 ∅) hA h.upper) ?_ ?_
  · intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl
  intro z
  have hh := Full.socket_slot g g hr (h.layout 0 ∅) hA h.upper 0 z
    (Full.exterior_empty F q)
  rw [hh,hh,Fin.cons_zero,Fin.cons_zero,hv _ (h.socket hA z),hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
