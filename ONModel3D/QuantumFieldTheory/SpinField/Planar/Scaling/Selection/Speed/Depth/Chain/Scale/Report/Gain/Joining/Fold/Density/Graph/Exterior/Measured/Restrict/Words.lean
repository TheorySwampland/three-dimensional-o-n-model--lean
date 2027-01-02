module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Space
import Mathlib.Tactic.Abel

/-! Two template slots suffice. A second short word can be tested against any supported old combination or against the first short word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book token)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open Reconcile
open Graph.Measure (Agrees Supported)
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction} {P : ℕ}
    {O : Multiset Flow.Mark.Leg → Prop} {X Y : Space Direction}


def letters (w : Flow.Family) :=
  (univ : Finset (Fin w.1)).val.map fun i => (w.2 i).pin

theorem cardinality (w : Flow.Family) : (letters w).card = w.1 := by
  simp [letters]

theorem reproduce (w : Flow.Family) :
    ((letters w).map (token Direction)).prod = Flow.Mark.word Direction w := by
  rw [letters,Multiset.map_map]
  rfl

theorem previous (h : Agrees L L' O (2*P)) (hx : Supported O X) : Same P L L' X := by
  refine ⟨h.read hx,fun v hv => ?_⟩
  rw [← reproduce]
  exact h.product hx ((cardinality v).le.trans (by omega))

theorem short (h : Agrees L L' O (2*P)) {w : Flow.Family} (hw : w.1 ≤ P) :
    Same P L L' (Flow.Mark.word Direction w) := by
  have hh (u : Flow.Family) (hu : u.1 ≤ 2*P) :
      L' (Flow.Mark.word Direction u) = L (Flow.Mark.word Direction u) := by
    simpa only [zero_add,reproduce] using h 0 (Or.inr rfl) (letters u)
      ((cardinality u).le.trans hu)
  refine ⟨hh w (by omega),fun v hv => ?_⟩
  rw [← Flow.Mark.word_join]
  exact hh _ (show v.1+w.1 ≤ 2*P by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict
end
