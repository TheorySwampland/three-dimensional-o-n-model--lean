module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When the reported sphere is blocked, its gate is an existing mark. The two closed halves remain within a constant logarithmic distance of the padded original diagram, even before admissibility of a configuration is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning)
open Flow.Room (Below tag seed)
open QFTInfra.Foundation (Point radius)
open Time (extent height Fits Enclosed fixedCost)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled}
    {w v : Flow.Family} {q : Sphere} {R : ℝ} {x y : Point 2}

theorem enclosed_below (h : Enclosed F R x w) (hv : Below F.ratio.val v w) :
    Enclosed F R x v := by
  intro i
  obtain ⟨j,hj⟩ := hv i
  rw [hj.center]
  exact ⟨(h j).1,(h j).2.1.trans hj.first,hj.last.trans (h j).2.2⟩

theorem recenter (h : Enclosed F R y w) (hd : radius (x-y) ≤ exp R) :
    Enclosed F (log 2 + R) x w := by
  intro i
  refine ⟨?_,(h.mono (le_add_of_nonneg_left (Real.log_nonneg one_le_two)) i).2⟩
  rw [Real.exp_add,Real.exp_log two_pos,two_mul]
  exact (Flow.Room.triangle _ y _).trans (add_le_add hd (h i).1)

theorem below_pad (F : Frame κ) (p : Hulled) : height F p.1 ≤ extent F p :=
  Time.height_mono (Flow.Room.old_pad p.1 p.2 F.ratio.val)

theorem gate_inside (hb : tag p ∈ F.blocked) :
    Enclosed F (extent F p) p.2.1 (seed (F.gate (tag p))) :=
  enclosed_below (Time.enclosed_pad F p.1 p.2) (Time.seam_below F (Flow.Room.blocked_at hb).1)

theorem gate_fit (hb : tag p ∈ F.blocked) : Fits (extent F p) (F.gate (tag p)) := by
  have h := (gate_inside hb (0 : Fin 1)).2
  exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (F.gate (tag p)).2.property).mpr h.1,
    (Real.log_le_iff_le_exp (F.gate (tag p)).2.property).mpr h.2⟩

theorem drop_extent (F : Frame κ) (p : Hulled) :
    extent F ((F.dropped (tag p)).1,p.2) ≤ extent F p :=
  Time.height_mono (((Time.inner_below F p.1 (F.gate (tag p))).join
    (Time.outer_below F p.1 (F.gate (tag p)))).pad p.2)

def branch (F : Frame κ) (i : Fin F.ends.count) (b : Bool) :=
  cond b (F.ends.outer i) (F.ends.inner i)

def branchCost (F : Frame κ) (i : Fin F.ends.count) (b : Bool) :=
  2*log 2 + fixedCost (branch F i b) F.ends.unit

theorem closed_extent (hb : tag p ∈ F.blocked) (i : Fin F.ends.count) (b : Bool) :
    extent F (F.closed i b (tag p),p.2) ≤ branchCost F i b + extent F p := by
  let q := F.gate (tag p)
  let E := fixedCost (branch F i b) F.ends.unit
  let R := extent F p
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 from one_le_two)
  have hE : 0 ≤ E := Time.fixedCost_nonneg _ _
  have hs : R ≤ log 2 + (E + R) := le_trans (le_add_of_nonneg_left hE)
    (le_add_of_nonneg_left hl)
  have hq : radius (p.2.1-q.1) ≤ exp R := (gate_inside hb (0 : Fin 1)).1
  have ht : Enclosed F (log 2 + (E+R)) p.2.1 ((branch F i b).at F.ends.unit q) :=
    recenter ((gate_fit hb).template F (branch F i b) F.ends.unit)
      (hq.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hE)))
  have hw := (Time.enclosed_pad F p.1 p.2).mono hs
  have hc : Enclosed F (log 2 + (E+R)) p.2.1 (F.closed i b (tag p)) := by
    cases b with
    | true => exact (enclosed_below hw (Time.inner_below F p.1 q)).join ht
    | false => exact (enclosed_below hw (Time.outer_below F p.1 q)).join ht
  have hr := (Time.fits_pad F p.1 p.2).mono hs
  refine ((hc.pad hr).bound hr.nonneg).trans_eq ?_
  unfold branchCost
  change log 2 + (log 2 + (E+R)) = 2*log 2 + E + R
  ring

theorem closed_height (hb : tag p ∈ F.blocked) (i : Fin F.ends.count) (b : Bool) :
    height F (F.closed i b (tag p)) ≤ branchCost F i b + extent F p :=
  (below_pad F (F.closed i b (tag p),p.2)).trans (closed_extent hb i b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
