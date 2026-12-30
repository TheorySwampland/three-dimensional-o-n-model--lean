module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complete response of a diagram to the marginal directions: the
diagram itself and all of its marked spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

namespace Motor

variable {κ : Type*} {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}

/-- A diagram, a marginal direction and the number of a marked sphere. -/
abbrev Site' (r : ℕ) := (Family × Fin r) × ℕ

/-- The marked sphere with the given number. -/
def seam (F : Frame κ) (p : Site' r) : Sphere := markSphere F.ratio p.1.1 p.2

theorem measurable_seam : Measurable (seam (r := r) F) := by
  have h (m : ℕ) : Measurable fun p : Family × Fin r => seam F (p,m) :=
    (measurable_markSphere F.ratio m).comp measurable_fst
  exact measurable_from_prod_countable_left h

/-- One side of the diagram at the marked sphere. -/
def half (F : Frame κ) (k : Bool) (p : Site' r) : Hulled :=
  (cond k (innerPart F.ratio.val (seam F p) p.1.1)
    (outerPart F.ratio.val F.ratio.property (seam F p) p.1.1),seam F p)

theorem measurable_half (k : Bool) : Measurable (half (r := r) F k) := by
  have h : Measurable fun p : Site' r => (p.1.1,seam F p) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_seam
  cases k with
  | false => exact ((measurable_outerPart _ _).comp h).prodMk measurable_seam
  | true => exact ((measurable_innerPart _).comp h).prodMk measurable_seam

theorem measurable_halfRow (k : Bool) : Measurable fun p : Site' r => (half F k p,p.1.2) :=
  (measurable_half k).prodMk (measurable_snd.comp measurable_fst)

/-- The weight of a diagram with a direction. -/
def plain (F : Frame κ) (r : ℕ) : Weight (Family × Fin r) := F.diagram.pull Prod.fst measurable_fst

/-- A sphere which contains a diagram. -/
def shelter (F : Frame κ) (N : Tuning κ) (w : Family) : Sphere :=
  ((slot w 0).center,F.tone (F.octave (breadth F.ratio.val w.2) + N.margin))

theorem measurable_shelter : Measurable (shelter F N) := by
  have h : Measurable fun p : ℤ => F.tone (p+N.margin) := measurable_from_top
  have hb : Measurable fun w : Family => breadth F.ratio.val w.2 :=
    measurable_family fun _ => measurable_breadth _
  exact (Item.measurable_center.comp (measurable_slot 0)).prodMk
    (h.comp (F.measurable_octave.comp hb))

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (M : Motor F N r o)

/-- The terms of the response of one marked sphere. -/
def edgeTerm (q : (Fin F.ends.count × Fin F.ends.count) × Fin 3) : F.Quantity o (Site' r) :=
  match q.2 with
  | 0 => F.scale ((((shut o true q.1.1).pull (half F true) (measurable_half _)).mul
      ((M.side false q.1.2).pull (fun p => (half F false p,p.1.2)) (measurable_halfRow _))).weigh
        (M.link'.pull (fun _ => q.1) measurable_const) rfl)
      ((plain F r).pull Prod.fst measurable_fst) (fun _ => -1) measurable_const
  | 1 => F.scale ((((shut o false q.1.2).pull (half F false) (measurable_half _)).mul
      ((M.side true q.1.1).pull (fun p => (half F true p,p.1.2)) (measurable_halfRow _))).weigh
        (M.link'.pull (fun _ => q.1) measurable_const) rfl)
      ((plain F r).pull Prod.fst measurable_fst) (fun _ => -1) measurable_const
  | 2 => F.scale ((((shut o true q.1.1).pull (half F true) (measurable_half _)).mul
      ((shut o false q.1.2).pull (half F false) (measurable_half _))).weigh
        (M.linkRow.pull (fun p : Site' r => (q.1,p.1.2)) (measurable_const.prodMk
          (measurable_snd.comp measurable_fst))) rfl)
      ((plain F r).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const

theorem edgeTerm_weight (q : (Fin F.ends.count × Fin F.ends.count) × Fin 3) :
    (M.edgeTerm q).weight = (plain F r).pull (Prod.fst : Site' r → Family × Fin r) measurable_fst := by
  obtain ⟨q,k⟩ := q
  fin_cases k <;> rfl

open scoped Classical in
/-- The kernel which counts the marked spheres. -/
def seams (p : Site' r) : ℝ := if IsMark p.1.1 p.2 then 1 else 0

theorem measurable_seams : Measurable (seams (r := r)) := by
  have h (m : ℕ) : MeasurableSet {w : Family | IsMark w m} :=
    ((Item.measurable_marks.comp (measurable_slot m)) measurableSet_Ioi).inter
      (measurableSet_le measurable_const (Item.measurable_height.comp (measurable_slot m)))
  exact measurable_from_prod_countable_left fun m => Measurable.ite (measurable_fst (h m))
    measurable_const measurable_const

/-- The response of all marked spheres. -/
def edges : F.Quantity o (Family × Fin r) :=
  Symbol.average (Measure.count : Measure ℕ)
    (Symbol.sum M.edgeTerm ((plain F r).pull Prod.fst measurable_fst) M.edgeTerm_weight)
    (plain F r) rfl measurable_seams ((measurable_size F.ratio.val).comp measurable_fst)
    (fun p => size_pos _ p.1) zero_le_one

/-- The weight of the response. -/
def loud (F : Frame κ) (r : ℕ) : Weight (Family × Fin r) :=
  Weight.grow (plain F r) (fun p => expense F.ratio.val p.1.2)
    ((measurable_size _).comp measurable_fst) fun p => size_pos _ p.1

/-- The complete response of a diagram. -/
def response : F.Quantity o (Family × Fin r) :=
  Symbol.sum (fun k : Bool => cond k
    (F.scale (M.answer.pull (fun p : Family × Fin r => ((p.1,shelter F N p.1),p.2))
      ((measurable_fst.prodMk (measurable_shelter.comp measurable_fst)).prodMk measurable_snd))
      (loud F r) (fun _ => 1) measurable_const)
    (F.scale M.edges (loud F r) (fun _ => 1) measurable_const)) (loud F r) fun k => by cases k <;> rfl

end Motor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
