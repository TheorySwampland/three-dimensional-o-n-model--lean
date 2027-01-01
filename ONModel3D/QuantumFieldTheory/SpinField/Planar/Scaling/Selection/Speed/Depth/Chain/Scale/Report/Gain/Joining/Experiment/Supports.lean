module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Early
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tests

/-! The initial, positive and arbitrary interval records expose no
information above the final letter and its private atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

open History (Stage grade)
open Joining.Shield.Layer.Sensor (parent)
open Joining.Shield.Layer (selectedPrefix)
open Joining.Shield.Frontier.Letter.Physical (feed_zero feed_succ extract)
open Recovery.Letter (Word)
variable {B U : Type} {b : U → B} {s : List (Stage (Word B m × U))}
    {h : L.Area n N} {Q : Ports (L.State B U)} {a : Mask s.length}

open StatisticalMechanics NonGaussian MeasureTheory Carrier
open History (atIndex Disclosure)
open Growth.Private (frame Frame)
open UniqueCFT.Report (Law)
variable [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    (r : Rows L B) (t : Balance.Track B ρ J b G) (p : Prices L B)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

namespace Rows

theorem early_start : Early L 0 (((r.volume t p hν).frame J).terminal b) := by
  refine ⟨fun _ _ _ _ hx hy => Eq.trans hx hy,?_⟩
  intro x y he z
  exact Prod.ext (funext fun _ => congrFun (input_eq (x := x) (y := y)
    (fun i hi => he i (by omega))) _) (congrFun (atom_eq (x := x) (y := y)
    (i := 0) (fun i hi => he i (by omega))) z)

theorem early_first (u : Stage (Word B m × U)) (S : Finset Site) :
    Early L 0 (front ((r.volume t p hν).frame J) u S) := by
  refine ⟨fun _ _ _ _ hx hy => Eq.trans hx hy,?_⟩
  intro x y he z
  exact congrArg (Prod.map History.single id) ((r.early_start t p hν).low x y he z)

theorem early_last (i : ℕ) : Early L (i+1) ((r.fine t p hν i).terminal b) := by
  refine ⟨fun _ _ _ _ hx hy => Eq.trans hx hy,?_⟩
  intro x y he z
  exact Prod.ext (funext fun _ => congrArg b (congrFun (atom_eq (x := x) (y := y)
    (i := i) (fun j hj => he j (by omega))) _)) (congrFun (atom_eq (x := x) (y := y)
    (i := i+1) (fun j hj => he j (by omega))) z)

theorem early_fine (i : ℕ) (u : Stage (Word B m × U)) (S : Finset Site) :
    Early L (i+1) (Passage.Cover.ports (r.fine t p hν i) u S) :=
  ⟨fun _ _ _ _ hx hy => Eq.trans hx hy,(r.early_last t p hν i).low⟩

theorem early_interval (i k : ℕ) :
    Early L (i+k+1) (Growth.terminal (r.volume t p hν).experiment i k) := by
  refine ⟨fun _ _ _ _ hx hy => ⟨fun d => (hx.1 d).trans (hy.1 d),hx.2.trans hy.2⟩,?_⟩
  intro x y he z
  exact ⟨fun _ => congrArg b (congrFun (atom_eq (x := x) (y := y) (i := i)
    (fun j hj => he j (by omega))) _),congrArg b (congrFun (atom_eq (x := x) (y := y)
    (i := i+k+1) (fun j hj => he j (by omega))) z)⟩

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
