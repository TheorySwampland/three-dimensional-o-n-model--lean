module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lowest

/-! All descendants of an arbitrary leaf are still real pixels. Matching
their laws suffices to identify the complete external reader. -/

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

open Reading (tip)

private theorem descend {L : Layout m} {n : ℕ} (h : k ≤ n)
    (hz : (k,z) ∈ (L.grow n).nodes) (p : Fin k → ↥(box m)) :
    tip m k z p ∈ (L.grow n).leaf := by
  induction k generalizing z with
  | zero => exact ((L.grow n).base _).mp hz
  | succ k ih =>
    have he := (L.grow n).closed k z hz (p 0)
    rw [L.below (by omega : k < n)] at he
    exact ih (by omega) he (Fin.tail p)

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

omit [Nonempty A] in
theorem tip_mem (hz : z ∈ a.layout.leaf) (d : ↥(box m)) (p : Fin a.depth → ↥(box m)) :
    tip m a.depth (child m z d) p ∈ (a.layout.grow (a.depth+1)).leaf := by
  have he := (a.layout.grow (a.depth+1)).closed a.depth z ((a.layout.priced _ _).mpr hz) d
  rw [a.layout.below (Nat.lt_succ_self _)] at he
  exact descend (Nat.le_succ _) he p

theorem prescribed (hz : z ∈ a.layout.leaf) (σ : SpinConfiguration 2)
    (P : Site → Law A)
    (he : ∀ d p e, ∀ h,
      a.readers.law (⟨tip m a.depth (child m z d) p,h⟩,e) σ =
        P (child m (tip m a.depth (child m z d) p) e)) :
    (a.readout H).read σ z =
      Law.array (fun d => ((push (fun _ => H))^[a.depth+1] P) (child m z d)) := by
  have hm : ∀ (i : ℕ) (w : Site),
      (∀ p : Fin i → ↥(box m), ∀ e, a.lowest H σ (child m (tip m i w p) e) =
        P (child m (tip m i w p) e)) →
      ((push (fun _ => H))^[i+1] (a.lowest H σ)) w = ((push (fun _ => H))^[i+1] P) w := by
    intro i
    induction i with
    | zero =>
      intro w hw
      exact congrArg (fun q => (Law.array q).bind H) (funext fun e => hw Fin.elim0 e)
    | succ i ih =>
      intro w hw
      rw [Function.iterate_succ_apply' _ _ P,Function.iterate_succ_apply' _ _ (a.lowest H σ),push,push]
      refine congrArg (fun q => (Law.array q).bind H) (funext fun d => ih _ ?_)
      intro p e
      simpa only [tip,Fin.cons_zero,Fin.tail_cons] using hw (Fin.cons d p) e
  rw [a.unroll_all H hz σ]
  refine congrArg Law.array (funext fun d => hm _ _ ?_)
  intro p e
  rw [a.lowest_child,dite_eq_left (a.tip_mem hz d p)]
  exact he _ _ _ _

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
