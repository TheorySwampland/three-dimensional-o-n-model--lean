module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Match

/-! The two complete subtrees are paired once all corresponding raw pixels
are paired. Only unpriced levels are traversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Recovery.Letter.Restart.Symmetry (digit site)
open Carrier.Spin (turn)
open Reading (tip)

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

local notation "R" => (a.layout.grow (a.depth+1))

def pixel (z : Site) (d : ↥(box m)) (p : Fin a.depth → ↥(box m)) (e : ↥(box m)) :=
  child m (tip m a.depth (child m z d) p) e

theorem paired (g : Group3) (σ τ : SpinConfiguration 2)
    {i : ℕ} {w : Site} (hi : i ≤ a.depth) (hz : (i,z) ∈ (R).nodes) (hw : (i,w) ∈ (R).nodes)
    (he : ∀ (p : Fin i → ↥(box m)) d y,
      (a.lowest H τ (child m (tip m i w p) d)).mass ((β g).symm y) =
      (a.lowest H σ (child m (tip m i z (digit g.1 m ∘ p)) (digit g.1 m d))).mass y) :
    Twins ((a.bottom H).original H a.depth) H β g (read (R).region σ) (read (R).region τ) i z w := by
  induction i generalizing z w with
  | zero =>
    have hz' := ((R).base z).mp hz
    have hw' := ((R).base w).mp hw
    refine Twins.leaf hz' hw' (fun d y => ?_)
    have h := he Fin.elim0 d y
    simp only [tip,a.lowest_child,dite_eq_left hw',dite_eq_left hz'] at h
    change ((a.bottom H).sensor ⟨w,hw'⟩ d (read _ τ)).mass _ =
      ((a.bottom H).sensor ⟨z,hz'⟩ (digit g.1 m d) (read _ σ)).mass _
    rw [bottom,a.readers.exact_read,a.readers.exact_read]
    exact h
  | succ i ih =>
    refine Twins.parent (ite_eq_left (by omega : i ≤ a.depth))
      (ite_eq_left (by omega : i ≤ a.depth)) fun d =>
        ih (by omega) ((R).closed i _ hz _) ((R).closed i _ hw _) ?_
    intro p e y
    have hall := he (Fin.cons d p) e y
    have hf : digit g.1 m ∘ (Fin.cons d p : Fin (i+1) → ↥(box m)) =
        Fin.cons (digit g.1 m d) (digit g.1 m ∘ p) := by
      funext j
      cases j using Fin.cases <;> simp
    simp only [hf,tip,Fin.cons_zero,Fin.tail_cons] at hall
    rw [a.layout.below (by omega : i < a.depth+1),a.layout.below (by omega : i < a.depth+1)]
    exact hall

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
