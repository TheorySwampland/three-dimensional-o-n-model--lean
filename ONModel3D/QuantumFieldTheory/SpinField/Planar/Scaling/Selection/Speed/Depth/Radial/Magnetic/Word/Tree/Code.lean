module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Stable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Fintype.EquivFin

/-! A countable code records the rounded geometry and the incidence
of the forest. Each datum is Borel on the space of valid drawings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x y : Data s}

abbrev Paths (s : Shape) := Option (Branch s) → Finset (Branch s)

abbrev Code (s : Shape) := (Branch s → ℕ) × (Branch s → Site) ×
  (Leg s → Fin 2 × ℕ) × Fin (Fintype.card (Paths s))

def code (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) : Code s :=
  (entry R T B x,anchor T x,
   (fun i => ((x.1 i).2.2,meshRadius (Identify.leg_mesh (spacing T) (x.1 i).2.1))),
   Fintype.equivFin (Paths s) (Mobius.Table.kids B x))

theorem measurable_code (R : Spacing) (T : ℝ) (hA : 2 ≤ A) (hB : A^2 < (B:ℝ)) :
    Measurable fun x : Drawing A B s => code R T B x.val := by
  have he : Measurable fun x : Data s => entry R T B x :=
    measurable_pi_iff.mpr fun i => (measurable_const.mul
      (((measurable_pi_apply (first i)).comp (measurable_size B)).mul_const (Real.exp T))).nat_floor
  have ha : Measurable fun x : Data s => anchor T x :=
    measurable_pi_iff.mpr fun i => (Collision.measurable_cell (spacing T)).comp
      ((measurable_pi_apply (first i)).comp measurable_center)
  have hu : Measurable fun r : Spacing => meshRadius (Identify.leg_mesh (spacing T) r) :=
    measurable_const.max (measurable_subtypeVal.inv.mul_const (spacing T).val).inv.nat_floor
  have hl : Measurable fun x : Data s => fun i =>
      ((x.1 i).2.2,meshRadius (Identify.leg_mesh (spacing T) (x.1 i).2.1)) :=
    measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_fst).snd.snd.prodMk
      (hu.comp ((measurable_pi_apply i).comp measurable_fst).snd.fst)
  have hk : Measurable fun x : Drawing A B s =>
      Fintype.equivFin (Paths s) (Mobius.Table.kids B x.val) := by
    intro u _
    apply IsOpen.measurableSet
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h := Mobius.Table.kids_stable hA hB
      (show x.val ∈ Weight.validClosure A B s from subset_closure x.property)
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually h] with y hy
    change Fintype.equivFin (Paths s) (Mobius.Table.kids B y.val) ∈ u
    rw [funext hy]
    exact hx
  exact (he.comp measurable_subtypeVal).prodMk ((ha.comp measurable_subtypeVal).prodMk
    ((hl.comp measurable_subtypeVal).prodMk hk))

theorem same_children (hx : Fits R T A B x) (hy : Fits R T A B y)
    (hc : code R T B x = code R T B y) (p : Option (Branch s)) :
    Forest.children A B x univ p = Forest.children A B y univ p := by
  rw [← Mobius.Table.kids_eq hx.outer hx.finer hx.valid,
    ← Mobius.Table.kids_eq hy.outer hy.finer hy.valid]
  exact congrFun ((Fintype.equivFin (Paths s)).injective
    (congrArg (fun c : Code s => c.2.2.2) hc)) p

theorem same_entry (hc : code R T B x = code R T B y) :
    entry R T B x = entry R T B y := congrArg Prod.fst hc

theorem same_anchor (hc : code R T B x = code R T B y) :
    anchor T x = anchor T y := congrArg (fun c : Code s => c.2.1) hc

theorem same_fit (hx : Fits R T A B x) (hy : Valid A B y)
    (hc : code R T B x = code R T B y) : Fits R T A B y :=
  ⟨hx.clearance,hx.finer,hx.small,hx.room,by rw [← same_entry hc]; exact hx.large,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
