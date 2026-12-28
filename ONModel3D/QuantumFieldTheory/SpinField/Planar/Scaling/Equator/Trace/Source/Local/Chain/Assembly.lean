module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Position

/-! Localize the actual marked position derivative. A skew edge
potential closes the triangle flux. The cost is the sum of the
two total-motion defects and the far and local posterior prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Selection.Observation.Estimate.Ward.Detector (position position_eq picked)
open Mesh.Chain (Jet Potential edgeFlux)

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {h a B M E : ℝ}
    {V : Jet} {H : Potential} {n : ℕ}

abbrev Plan (T : Grid.Table I) (V : Jet) (H : Potential) (M : ℝ) :=
  ∀ j, Patch {T with root := j} V (edgeFlux H) M

def kept (ν : Grid.Law) (D : Plan T V H M) (p : Sample I) :=
  ∑ j, (D j).read ν p

def localCost (ν : Grid.Law) (D : Plan T V H M) (h a B c : ℝ) (n : ℕ) :=
  ∑ j, (D j).cost ν h a B c n

def block (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (H : Potential) (M : ℝ)
    (p : Sample I) :=
  ∑ j, (row ν {T with root := j} V (edgeFlux H) M 2 p +
    row ν {T with root := j} V (edgeFlux H) M 3 p)

def discarded (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (H : Potential) (M : ℝ)
    (p : Sample I) :=
  Chain.defect T ν (output T.signal p) M V (edgeFlux H)

def motionError (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (H : Potential)
    (p : Sample I) :=
  let R := Chain.Table.ofPosterior T.pos ν T.signal T.velocity (output T.signal p)
  R.pairError V + R.tripleError V H

theorem assembly (ν : Grid.Law) (T : Grid.Table I) (V : Jet)
    (hH : ∀ x y, H y x = -H x y) (M : ℝ) (e : Fin n ↪ I × Fin 2) (c : ℝ) (p : Sample I) :
    position T V ν e c p =
      (block ν T V H M p + discarded ν T V H M p - motionError ν T V H p) *
        mark T e c p := by
  let R := Chain.Table.ofPosterior T.pos ν T.signal T.velocity (output T.signal p)
  have he : block ν T V H M p + discarded ν T V H M p =
      R.positionSum V + R.pairError V + R.tripleError V H :=
    (Chain.root_pair_triple T ν (output T.signal p) M V
      (Chain.edgeFlux_closed hH)).trans (R.assembly V H)
  rw [he]
  change R.positionSum V * _ = (R.positionSum V + _ + _ - (R.pairError V + R.tripleError V H)) * _
  rw [add_assoc, add_sub_cancel_right]
  rfl

theorem kept_bound (D : Plan T V H M) (ht : Bounds ν h a B T)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (block ν T V H M p - kept ν D p) * mark T e c p) (localCost ν D h a B c n) := by
  let f (p : Sample I) (j : I) :=
    (row ν {T with root := j} V (edgeFlux H) M 2 p +
      row ν {T with root := j} V (edgeFlux H) M 3 p - (D j).read ν p) * mark T e c p
  have he := MeanAbs.sum_price (s := Finset.univ) (f := f) (b := fun j => (D j).cost ν h a B c n)
    fun j _ => (D j).bound (ht.reroot j) hh ha hB e c
  exact he.congr (fun p => by rw [block, kept, ← Finset.sum_sub_distrib, Finset.sum_mul])

def farPrice (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (H : Potential)
    (h a B c M : ℝ) (n : ℕ) (j : (Fin 2 → I) → Fin 2) (k : (Fin 3 → I) → Fin 3) :=
  omittedCost ν T V (edgeFlux H) h a B c M n j +
    omittedCost ν T V (edgeFlux H) h a B c M n k

theorem position_bound (D : Plan T V H M) (ht : Bounds ν h a B T)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (hH : ∀ x y, H y x = -H x y)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) (j : (Fin 2 → I) → Fin 2) (k : (Fin 3 → I) → Fin 3)
    (hr : MeanAbs (joint ν I).toMeasure (fun p => motionError ν T V H p * mark T e c p) E) :
    MeanAbs (joint ν I).toMeasure (fun p => position T V ν e c p - kept ν D p * mark T e c p)
      (localCost ν D h a B c n + farPrice ν T V H h a B c M n j k + E) := by
  have ho {m : ℕ} := omitted_bound (m := m) ht hh ha hB V (edgeFlux H) e c M
  have hp := kept_bound D ht hh ha hB e c
  refine ((hp.add ((ho j).add (ho k))).sub hr).congr ?_
  intro p
  rw [assembly ν T V hH M, discarded, Chain.defect]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
