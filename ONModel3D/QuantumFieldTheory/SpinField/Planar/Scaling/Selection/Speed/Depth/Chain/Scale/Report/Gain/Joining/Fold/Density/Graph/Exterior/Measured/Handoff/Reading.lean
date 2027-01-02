module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Clear
import Mathlib.Tactic.Linarith

/-! The exterior observation multiplies the open state directly by the current, at its physical center and before extracting any component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type} {F : Frame κ} {q g : Sphere} {N : Tuning κ} {v : Flow.Family}
    {n k j m P : ℕ} {b : Book κ} {L : Space Direction →ₗ[Direction] Direction}

open PowerSeries (coeff C)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {r : ℕ} {V : Flow.Family → ℝ} (s : F.Solvable ι N r o V)
    (hf : Fit F) (hp : Flow.Slot.Placement F (1/3)) (ha : Flow.Room.Ample F N F.bound)
    (h : Separate F v q)

open Flow.Mark.Tree (nodes mem_nodes hole_bound)
open Letter.Period.Magnetic.Insertion.Tree (encloses)

include hf h

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem Separate.outside (i : Flow.Item) (hi : i ∈ nodes v) :
    ¬ Touch.surrounds F q i := by
  obtain ⟨z,rfl⟩ := mem_nodes.mp hi
  intro ht
  unfold Touch.surrounds at ht
  exact (ht.trans_le (hole_bound hf.one F.ratio_ge (v.2 z))).not_ge
    ((le_add_of_nonneg_left q.2.property.le).trans
      ((h z).le.trans (le_add_of_nonneg_right q.2.property.le)))

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem Separate.reader (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (G : Sphere → Matrix κ κ Direction) (hc : Flow.Room.ClearAt F v q) (X : Space Direction) :
    Touch.reader b L G hf hc X = L (state b L G F v * X) := by
  have hv := Reconcile.Dynamic.evaluates b L G hf hc.legal
  rw [Touch.reader_apply]
  exact congrArg L ((encloses _ hf.one F.ratio_ge _ _).unique
    (hv.clear (h.outside hf) X) hf.one F.ratio_ge)

theorem Separate.raw (Z : Flow.Family → Direction) (G : ℤ → Matrix κ κ Direction)
    (R : ℤ → Direction) (l : ℕ) (i : ι) :
    Term.raw s Z G R l i (v,q) =
      Current.Insert.value s Z (G (Term.armTime F (v,q) l)) (v,q) l i := by
  rw [Term.raw,Term.adjust,ite_eq_left (h.count hf)]
  have hs (A : Hulled → Direction) (d : ℕ) : Term.split F Z G A d (v,q) = A (v,q) := by
    cases d
    · rfl
    simp only [Term.split,ite_eq_right (h.free hf)]
  rw [hs]
  rfl

include hp ha

theorem Separate.measured (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (hc : Flow.Room.ClearAt F v q) (l : ℕ) (i : ι) :
    Current.Insert.measuredValue s b L (v,q) l i =
      ∑ c, C (s.spread (c,i)) * L (state b L (dual b L) F v * Limb.current b F L q l c) := by
  rw [Current.Insert.reading s b L hf hc hp ha]
  exact sum_congr rfl fun c _ => congrArg (_ * ·) (h.reader hf b L _ hc _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
