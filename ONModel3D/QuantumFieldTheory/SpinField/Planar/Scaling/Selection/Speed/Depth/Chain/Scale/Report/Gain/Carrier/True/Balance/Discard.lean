module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density

/-! Discarding any part of the exterior can only reduce the
discrepancy between an observation and its spliced law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Meet.Reading (project fiber)
open Meet.Taylor (loss)
open Real (log exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {S U V W : Finset Site}

private def repair (h : S ⊆ U) (x : ↥U → A) (z : ↥(V \ S) → A) (i : ↥V) : A :=
  if hi : i.val ∈ U then x ⟨i.val,hi⟩ else
    z ⟨i.val,mem_sdiff.mpr ⟨i.property,fun hs => hi (h hs)⟩⟩

theorem splice_fiber (p : Letters A) (hs : S ⊆ W) (hw : W ⊆ U) (hu : U ⊆ V) (x : ↥U → A) :
    (∑ y : ↥V → A with project hu y = x, splice p (hw.trans hu) S y) =
      splice p hw S x := by
  let hv : V \ S ⊆ V := sdiff_subset
  let h : U \ S ⊆ V \ S := sdiff_subset_sdiff hu (Subset.refl S)
  have he := fiber p.toMeasure h (project sdiff_subset x)
  change (∑ z : ↥(V \ S) → A with project h z = project sdiff_subset x,
    entries p (V \ S) z) = entries p (U \ S) (project sdiff_subset x) at he
  conv_rhs => rw [splice,← he,sum_mul]
  refine sum_bij' (fun y _ => project hv y) (fun z _ => repair (hs.trans hw) x z) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,congrArg (project sdiff_subset) (mem_filter.mp hy).2⟩
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,funext fun i => dite_eq_left i.property⟩
  · intro y hy
    funext i
    by_cases hi : i.val ∈ U
    · rw [repair,dite_eq_left hi]
      exact (congrFun (mem_filter.mp hy).2 ⟨i.val,hi⟩).symm
    exact dite_eq_right hi
  · intro z hz
    funext i
    change repair (hs.trans hw) x z ⟨i.val,hv i.property⟩ = z i
    by_cases hi : i.val ∈ U
    · rw [repair,dite_eq_left hi]
      exact (congrFun (mem_filter.mp hz).2
        ⟨i.val,mem_sdiff.mpr ⟨hi,(mem_sdiff.mp i.property).2⟩⟩).symm
    exact dite_eq_right hi
  · intro y hy
    exact congrArg (fun w => entries p (V \ S) (project hv y) * inside p W S (project hw w))
      (mem_filter.mp hy).2

theorem discard (p : Letters A) (hs : S ⊆ W) (hw : W ⊆ U) (hu : U ⊆ V) :
    discrepancy p hw S ≤ discrepancy p (hw.trans hu) S := by
  unfold discrepancy
  conv_rhs => rw [← sum_fiberwise univ (project (A := A) hu)]
  refine sum_le_sum fun x _ => ?_
  have he := fiber p.toMeasure hu x
  change (∑ y : ↥V → A with project hu y = x, entries p V y) = entries p U x at he
  rw [← he,← splice_fiber p hs hw hu x,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
