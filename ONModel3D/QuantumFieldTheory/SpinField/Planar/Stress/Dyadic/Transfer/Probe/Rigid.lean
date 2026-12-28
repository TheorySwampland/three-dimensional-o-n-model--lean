module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Match

/-! Rows for a total motion are summed over one free label. Terms
with no preimage under the crop embedding are necessarily long. The
bracket terms in the row identities have no free label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Posterior Scaling
open Mesh.Chain (MeanAbs observedTable)
open Mesh.Root (Nets)
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J} {e : J ↪ I ⊕ Fin 2}
    {b : Spacing} {u : Test} {h a B m D R C w E G : ℝ} {n : ℕ}

private theorem Design.total (ht : Design T ν b u h a B m D R C w E)
    {F H : Probe.Sample (I ⊕ Fin 2) → ℝ}
    (hf : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure F
      (Fintype.card (I ⊕ Fin 2) * axisPrice h a B D R E))
    (hh : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure H (axisPrice h a B D R E)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun p => F p - H p)
      (shiftPrice h a B D R E) := by
  refine (hf.sub hh).mono ?_
  rw [shiftPrice, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((card_le_dimension _).trans ht.dimension) ht.axis_nonneg) le_rfl

theorem Design.pairRow_gap (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ Support.active u)
    (p q : Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun z =>
      ((observedTable T ν z).pairRow (e U.root) p q -
        (observedTable U ν (Trim.restrict e z)).pairRow U.root p q) * (Probe.product T z - m))
      (shiftPrice h a B D R E) := by
  let f (z : Probe.Sample (I ⊕ Fin 2)) i :=
    (observedTable T ν z).pairAt i (e U.root) (Chain.probe p) (Chain.probe q) *
      (Probe.product T z - m)
  let g (z : Probe.Sample (I ⊕ Fin 2)) i :=
    (observedTable U ν (Trim.restrict e z)).pairAt i U.root (Chain.probe p) (Chain.probe q) *
      (Probe.product T z - m)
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

theorem Design.tripleRow_gap (ht : Design T ν b u h a B m D R C w E)
    (hc : Crop T U e ν b h w E) (hj : T.pos (e U.root) ∈ Support.active u)
    (j k : J) (hr : j = U.root ∨ k = U.root) (p q r : Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (fun z =>
      ((observedTable T ν z).tripleRow (e j) (e k) p q r -
        (observedTable U ν (Trim.restrict e z)).tripleRow j k p q r) * (Probe.product T z - m))
      (shiftPrice h a B D R E) := by
  let f (z : Probe.Sample (I ⊕ Fin 2)) i :=
    (observedTable T ν z).tripleAt i (e j) (e k) (Chain.probe p) (Chain.probe q) (Chain.probe r) *
      (Probe.product T z - m)
  let g (z : Probe.Sample (I ⊕ Fin 2)) i :=
    (observedTable U ν (Trim.restrict e z)).tripleAt i j k
      (Chain.probe p) (Chain.probe q) (Chain.probe r) * (Probe.product T z - m)
  have ha : T.pos (e j) ∈ Support.active u ∨ T.pos (e k) ∈ Support.active u := by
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

theorem Design.tripleRow_far (ht : Design T ν b u h a B m D R C w E)
    (j k : I ⊕ Fin 2) (ha : T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u)
    (hf : ¬ Chain.close T w 2 ![j,k]) (p q r : Axis) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun z => (observedTable T ν z).tripleRow j k p q r * (Probe.product T z - m))
      (shiftPrice h a B D R E) := by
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
      (Probe.product T z - m)) (fun i => ht.triple_far i j k ha (hh i) hp hq hr)
  have hl := ht.pair_far j k ha hf (slot_bracket R p q) hr
  have hu := ht.pair_far j k ha hf hr (slot_bracket R p q)
  have hd := (hl.sub hu).div two_pos
  refine (ht.total hs (hd.mono (by linarith))).congr ?_
  intro z
  simp only [Chain.Table.tripleRow, ← Finset.sum_mul]
  ring

theorem Design.short_vertex (ht : Design T ν b u h a B m D R C w E)
    (hf : Fitted T ν b u h w m E G) (j : I ⊕ Fin 2) (hj : T.pos j ∈ Support.active u) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (Probe.vertexTerm ν T u m j)
      (36 * rigidCost u R C * (shiftPrice h a B D R E + G)) := by
  obtain ⟨J, hJ, U, e, rfl, hc, V, hp, _⟩ := hf.extract hj
  exact Probe.vertex_of_trim V U.root (ht.toUniform.vertex _) (ht.pairRow_gap hc hj) (hp _)

theorem Design.short_edge (ht : Design T ν b u h a B m D R C w E)
    (hf : Fitted T ν b u h w m E G)
    (j k : I ⊕ Fin 2) (hjk : j ≠ k)
    (ha : T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u)
    (hd : Chain.close T w 2 ![j,k]) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (Probe.edgeTerm ν T u m j k)
      (216 * rigidCost u R C * (shiftPrice h a B D R E + G)) := by
  have hl : ∃ l : Fin 2, T.pos (![j,k] l) ∈ Support.active u := by
    rcases ha with h' | h'
    · exact ⟨0,h'⟩
    · exact ⟨1,h'⟩
  obtain ⟨l, hl⟩ := hl
  obtain ⟨J, hJ, U, e, he, hc, V, _, hh⟩ := hf.extract hl
  have hs (i : Fin 2) : ![j,k] i ∈ Set.range e := by
    apply hc.trim.covers
    change Critical.Interaction.radius (T.pos (![j,k] i) - T.pos (e U.root)) ≤ 100 * w
    rw [← he]
    exact (hd i l).trans (by linarith only [ht.width])
  have hr : j = e U.root ∨ k = e U.root := by
    fin_cases l
    · exact .inl he
    · exact .inr he
  rw [he] at hl
  obtain ⟨p, hp⟩ := (show j ∈ Set.range e from hs 0)
  obtain ⟨q, hq⟩ := (show k ∈ Set.range e from hs 1)
  subst j
  subst k
  have hpq : p ≠ q := fun eq => hjk (congrArg e eq)
  have hroot : p = U.root ∨ q = U.root := hr.imp (fun h => e.injective h) (fun h => e.injective h)
  exact Probe.edge_of_trim V p q hpq (ht.toUniform.edge _ _)
    (ht.tripleRow_gap hc hl p q hroot) (hh _ _ hpq)

theorem Uniform.rigid_of_fitted (ht : Uniform T u h a B m D R C)
    (hb : Probe.Bounds ν h a B T) (hs : Support.Inside T b h)
    (hw : 0 < w) (hw' : 8 * h ≤ w)
    (hd : ∀ δ, Nets.shellScale δ → 8 * h ≤ δ * w)
    (hp : Protected T ν b u h w E) (hf : Fitted T ν b u h w m E G) (hG : 0 ≤ G) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (Probe.rigidTest ν T u m)
      (144 * D ^ 2 * rigidCost u R C * (shiftPrice h a B D R E + G)) := by
  have hd' : Design T ν b u h a B m D R C w E := ⟨ht, hb, hs, hw, hw', hd, hp⟩
  refine ht.rigid (add_nonneg hd'.shift_nonneg hG) (hd'.short_vertex hf) ?_
  intro j k hjk ha
  by_cases hm : Chain.close T w 2 ![j,k]
  · exact hd'.short_edge hf j k hjk ha hm
  have hc := rigidCost_pos u ht.radius ht.positive
  exact (Probe.edge_of_row j k (ht.edge j k) (hd'.tripleRow_far j k ha hm)).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
