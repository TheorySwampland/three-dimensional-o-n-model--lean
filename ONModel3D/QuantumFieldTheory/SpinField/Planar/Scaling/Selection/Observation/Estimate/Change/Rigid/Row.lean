module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Match

/-! # Compare the complete pair and triple rows including bracket corrections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

private theorem Design.total (ht : Design T ν b u η h a B m D R w E G)
    {F H : Probe.Sample I → ℝ}
    (hf : MeanAbs (joint ν I).toMeasure F
      (Fintype.card I * axisPrice h a B m ρ D R E))
    (hh : MeanAbs (joint ν I).toMeasure H (axisPrice h a B m ρ D R E)) :
    MeanAbs (joint ν I).toMeasure (fun p => F p - H p)
      (shiftPrice h a B m ρ D R E) := by
  refine (hf.sub hh).mono ?_
  rw [shiftPrice, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((card_le_dimension _).trans ht.dimension) ht.axis_nonneg) le_rfl

theorem Design.pairRow_gap (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ u)
    (p q : Axis) :
    MeanAbs (joint ν I).toMeasure (fun z =>
      ((observedTable T ν z).pairRow (e U.root) p q -
        (observedTable U ν (Trim.restrict e z)).pairRow U.root p q) * Report.mark T η m z)
      (shiftPrice h a B m ρ D R E) := by
  let f (z : Probe.Sample I) i :=
    (observedTable T ν z).pairAt i (e U.root) (Chain.probe p) (Chain.probe q) *
      Report.mark T η m z
  let g (z : Probe.Sample I) i :=
    (observedTable U ν (Trim.restrict e z)).pairAt i U.root (Chain.probe p) (Chain.probe q) *
      Report.mark T η m z
  have hp : Slot R (Chain.probe p) := slot_probe R p
  have hq : Slot R (Chain.probe q) := slot_probe R q
  have hs := MeanAbs.change_sum e.injective f g
    (fun i hi => ht.pair_far i (e U.root) (.inr hj)
      (fun he => not_le.mpr (hc.outside ht.width hi) (he 0 1)) hp hq)
    (fun i => (ht.pair_gap hc hj i U.root (.inr rfl) hp hq).congr
      (fun _ => sub_mul _ _ _))
  have hd := (ht.read_gap hc (slot_bracket R p q)).div two_pos
  refine (ht.total hs (hd.mono (by linarith only [ht.axis_nonneg]))).congr ?_
  intro z
  simp only [f, g, Chain.Table.pairRow, ← Finset.sum_mul]
  ring

theorem Design.tripleRow_gap (ht : Design T ν b u η h a B m D R w E G)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ u)
    (j k : J) (hr : j = U.root ∨ k = U.root) (p q r : Axis) :
    MeanAbs (joint ν I).toMeasure (fun z =>
      ((observedTable T ν z).tripleRow (e j) (e k) p q r -
        (observedTable U ν (Trim.restrict e z)).tripleRow j k p q r) * Report.mark T η m z)
      (shiftPrice h a B m ρ D R E) := by
  let f (z : Probe.Sample I) i :=
    (observedTable T ν z).tripleAt i (e j) (e k) (Chain.probe p) (Chain.probe q) (Chain.probe r) *
      Report.mark T η m z
  let g (z : Probe.Sample I) i :=
    (observedTable U ν (Trim.restrict e z)).tripleAt i j k
      (Chain.probe p) (Chain.probe q) (Chain.probe r) * Report.mark T η m z
  have ha : T.pos (e j) ∈ u ∨ T.pos (e k) ∈ u := by
    rcases hr with rfl | rfl
    · exact .inl hj
    · exact .inr hj
  have hp : Slot R (Chain.probe p) := slot_probe R p
  have hq : Slot R (Chain.probe q) := slot_probe R q
  have hr' : Slot R (Chain.probe r) := slot_probe R r
  have hs := MeanAbs.change_sum e.injective f g
    (fun i hi => ht.triple_far i (e j) (e k) ha (hc.long ht.width hi j k hr) hp hq hr')
    (fun i => (ht.triple_gap hc hj i j k hr hp hq hr').congr (fun _ => sub_mul _ _ _))
  have hl := ht.pair_gap hc hj j k hr (slot_bracket R p q) hr'
  have hu := ht.pair_gap hc hj j k hr hr' (slot_bracket R p q)
  have hd := (hl.sub hu).div two_pos
  refine (ht.total hs (hd.mono (by linarith))).congr ?_
  intro z
  simp only [f, g, Chain.Table.tripleRow, ← Finset.sum_mul]
  ring

theorem Design.tripleRow_far (ht : Design T ν b u η h a B m D R w E G)
    (j k : I) (ha : T.pos j ∈ u ∨ T.pos k ∈ u)
    (hf : ¬ Chain.close T w 2 ![j,k]) (p q r : Axis) :
    MeanAbs (joint ν I).toMeasure
      (fun z => (observedTable T ν z).tripleRow j k p q r * Report.mark T η m z)
      (shiftPrice h a B m ρ D R E) := by
  have hh (i) : ¬ Chain.close T w 3 ![i,j,k] := by
    intro h
    apply hf
    intro a b
    simpa only [Matrix.cons_val_succ] using h a.succ b.succ
  have hp : Slot R (Chain.probe p) := slot_probe R p
  have hq : Slot R (Chain.probe q) := slot_probe R q
  have hr : Slot R (Chain.probe r) := slot_probe R r
  have hs := MeanAbs.sum (u := fun z i =>
    (observedTable T ν z).tripleAt i j k (Chain.probe p) (Chain.probe q) (Chain.probe r) *
      Report.mark T η m z) (fun i => ht.triple_far i j k ha (hh i) hp hq hr)
  have hl := ht.pair_far j k ha hf (slot_bracket R p q) hr
  have hu := ht.pair_far j k ha hf hr (slot_bracket R p q)
  have hd := (hl.sub hu).div two_pos
  refine (ht.total hs (hd.mono (by linarith))).congr ?_
  intro z
  simp only [Chain.Table.tripleRow, ← Finset.sum_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
