module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! A finite public height report of any prescribed accuracy.
The first minimizing center in a fixed enumeration resolves ties.
Every label retains positive weight under a full support height law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize

open MeasureTheory Metric

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {π : Measure E} [Measure.IsOpenPosMeasure π]

private theorem nearest (T : Finset E) (hT : T.Nonempty) :
    ∃ u : E → ↥T, Measurable u ∧ ∀ x, ∀ i : ↥T, dist x (u x).val ≤ dist x i.val := by
  classical
  have : Nonempty ↥T := hT.to_subtype
  obtain ⟨g,hg⟩ := exists_surjective_nat ↥T
  have hm (x : E) : ∃ n, ∀ i : ↥T, dist x (g n).val ≤ dist x i.val := by
    obtain ⟨i,hi⟩ := Finite.exists_min (fun j : ↥T => dist x j.val)
    obtain ⟨n,rfl⟩ := hg i
    exact ⟨n,hi⟩
  refine ⟨fun x => g (Nat.find (hm x)),(measurable_of_countable g).comp
    (measurable_find hm fun n => ?_),fun x => Nat.find_spec (hm x)⟩
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet

omit [BorelSpace E] in
private theorem nearest_pos (T : Finset E) {u : E → ↥T}
    (hu : ∀ x, ∀ i : ↥T, dist x (u x).val ≤ dist x i.val) (i : ↥T) :
    0 < π (u ⁻¹' {i}) := by
  let A := {j : ↥T // j ≠ i}
  let U := ⋂ j : A, {x | dist x i.val < dist x j.val.val}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hi : i.val ∈ U := by
    refine Set.mem_iInter.mpr fun j => ?_
    change dist i.val i.val < dist i.val j.val.val
    rw [dist_self]
    exact dist_pos.mpr (fun h => j.property (Subtype.ext h.symm))
  refine (ho.measure_pos π ⟨i.val,hi⟩).trans_le (measure_mono fun x hx => ?_)
  change u x = i
  by_contra he
  exact (not_lt_of_ge (hu x i)) (Set.mem_iInter.mp hx ⟨u x,he⟩)

variable [CompactSpace E]

theorem height (π : Measure E) [IsProbabilityMeasure π] [Measure.IsOpenPosMeasure π]
    {d : ℝ} (hd : 0 < d) :
    ∃ (T : Finset E) (u : E → ↥T), Measurable u ∧ (∀ i, 0 < π (u ⁻¹' {i})) ∧
      ∀ x y, u x = u y → dist x y < d := by
  classical
  obtain ⟨S,_,hs,hc⟩ := (isCompact_univ (X := E)).finite_cover_balls (half_pos hd)
  let T := hs.toFinset
  have hv (x : E) : ∃ i : ↥T, dist x i.val < d/2 := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    exact ⟨⟨i,hs.mem_toFinset.mpr hi⟩,hx⟩
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  obtain ⟨i,_⟩ := hv x
  obtain ⟨u,hu,hh⟩ := nearest T ⟨i.val,i.property⟩
  have he (x : E) : dist x (u x).val < d/2 := by
    obtain ⟨j,hj⟩ := hv x
    exact (hh x j).trans_lt hj
  refine ⟨T,u,hu,nearest_pos T hh,fun x y h => ?_⟩
  have hx := he x
  rw [h] at hx
  exact (dist_triangle_right x y (u y).val).trans_lt
    ((add_lt_add hx (he y)).trans_eq (add_halves d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize
