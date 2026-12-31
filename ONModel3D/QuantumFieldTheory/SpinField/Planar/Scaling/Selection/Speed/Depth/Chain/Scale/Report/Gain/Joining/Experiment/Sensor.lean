module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Projection

/-! An unpriced subtree inside the planar chart is the actual iterated
microscopic sensor at its root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

/-- A complete local subtree rooted at a named node. Only its descendants
need to lie inside the chart. -/
inductive Placed (v : Rows R B) (H : Word B m → Law B) (P : Sensor B 0 ℓ) :
    ℕ → Site → Prop
  | leaf {z : Site} (hz : z ∈ R.leaf)
      (h : ∀ d σ, v.sensor ⟨z,hz⟩ d (read R.region σ) = P.read σ (child m z d)) :
      Placed v H P 0 z
  | parent {i : ℕ} {z : Site} (h : v.rule i z = H)
      (hd : ∀ d, R.down i z d = child m z d)
      (hc : ∀ d, Placed v H P i (child m z d)) : Placed v H P (i+1) z

theorem Placed.output (h : Placed v H P k z) (σ : SpinConfiguration 2) :
    v.output H (read R.region σ) k z = (Recovery.Layer.Band.Tree.iterate (fun _ => H) P k).output.read σ z := by
  rw [iterate_read]
  induction h with
  | leaf hz h =>
    rw [Rows.output,Rows.start,dite_eq_left hz]
    simp only [h]
    rfl
  | parent h hd _ ih =>
    rw [Rows.output,h,Function.iterate_succ_apply']
    simp only [hd,ih]
    rfl

theorem Extends.Agrees.reading
    (h : ∀ σ, Extends.Agrees L k H r v (read L.region σ) (read R.region σ))
    (x : ↥L.leaf) (d : ↥(box m))
    (hz : R.down k x.val d = Recovery.Layer.Band.Tree.child m x.val d)
    (hp : Placed v H P k (Recovery.Layer.Band.Tree.child m x.val d)) (σ : SpinConfiguration 2) :
    r.sensor x d (read L.region σ) =
      (Recovery.Layer.Band.Tree.iterate (fun _ => H) P k).output.read σ (Recovery.Layer.Band.Tree.child m x.val d) := by
  rw [← h σ x d,hz,hp.output σ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
