module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer

/-! Joint label probabilities are the integrals of the actual label
indicators on exterior cells, for any realization of the finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Matrix
open Recovery.Block.Variation (cell measurable_cell integral_values)
open Label (tag labels)
open Redraw (flag)

variable {Ω X Y U V Z I J : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
    {μ : Measure Ω} [IsFiniteMeasure μ]

def ring (q : Ω → (X × U) × (Y × V)) (x : Ω) := ((q x).1.2,(q x).2.2)

def signal (q : Ω → (X × U) × (Y × V)) (a : X × U → I) (b : Y × V → J)
    (i : I × J) (x : Ω) :=
  flag i.1 (a (q x).1) * flag i.2 (b (q x).2)

variable {q : Ω → (X × U) × (Y × V)} {z : Ω → Z}
    {P : Matrix ((X × U) × (Y × V)) Z ℝ}

omit [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass U]
  [MeasurableSingletonClass V] [DecidableEq U] [DecidableEq V] in
theorem measurable_ring (hq : Measurable q) : Measurable (ring q) :=
  hq.fst.snd.prodMk hq.snd.snd

omit [DecidableEq U] [DecidableEq V] in
theorem mem_signal (a : X × U → I) (b : Y × V → J) (hq : Measurable q) (i : I × J) :
    MemLp (signal q a b i) 2 μ := by
  have hm : Measurable (signal q a b i) :=
    (measurable_of_countable (fun x : (X × U) × (Y × V) =>
      flag i.1 (a x.1) * flag i.2 (b x.2))).comp hq
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun x => ?_
  unfold signal flag
  split_ifs <;> norm_num

theorem signal_integral (a : X × U → I) (b : Y × V → J) (hq : Measurable q)
    (hP : ∀ x k, μ.real (cell q x ∩ cell z k) = P x k)
    (w : U × V) (k : Z) (i : I × J) :
    (∫ x in cell (fun y => (ring q y,z y)) (w,k), signal q a b i x ∂μ) =
      labels a b P ((i.1,w.1),(i.2,w.2)) k := by
  let y := ((i.1,w.1),(i.2,w.2))
  let φ (p : (X × U) × (Y × V)) : ℝ := if Prod.map (tag a) (tag b) p = y then 1 else 0
  have he : (cell (ring q) w).indicator (signal q a b i) = φ ∘ q := by
    funext x
    simp only [Function.comp_apply, φ, Prod.map, y, tag, Set.indicator,
      cell, Set.mem_ofPred_eq, ring, signal, flag, Prod.ext_iff]
    split_ifs <;> simp_all
  have hc : cell (fun y => (ring q y,z y)) (w,k) = cell (ring q) w ∩ cell z k := by
    ext x
    simp only [cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.mk.injEq]
  rw [hc, ← Measure.restrict_restrict (measurable_cell (measurable_ring hq) w),
    ← integral_indicator (measurable_cell (measurable_ring hq) w), he]
  refine (integral_values (μ := μ.restrict (cell z k)) hq φ).trans ?_
  simp only [measureReal_restrict_apply (measurable_cell hq _), hP, labels, Label.table,
    Matrix.of_apply, Redraw.mass, Redraw.fiber, Finset.sum_filter, col_apply, φ, y,
    mul_ite, mul_one, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
