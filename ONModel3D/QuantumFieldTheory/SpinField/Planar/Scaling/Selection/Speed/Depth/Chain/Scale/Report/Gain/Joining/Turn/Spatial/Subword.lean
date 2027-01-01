module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Replace

/-! Compute the marginal over every subset by placing a unit graph at the unselected positions of the very same tester. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Finset MeasureTheory Reference
open scoped Classical
open Translation (event event_mean Tilt)
open Recovery.Letter (Word)

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V Y : Finset Site} {m : ℕ}
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ)
    (Q₀ : Word A m → E) (u : E)
    (x : ↥Y → Word A m)

def restrictWord (Q₀ : Word A m → E) (u : E) (x : ↥Y → Word A m) (i : ↥V) :=
  if h : i.val ∈ Y then Q₀ (x ⟨i.val,h⟩) else u

omit [Fintype A] in
theorem restrictWord_eq (Q₁ : Word A m → E)
    (h : ∀ y i w, O.toContinuousLinearMap y i (Q₀ w) = O.toContinuousLinearMap y i (Q₁ w)) :
    O (restrictWord Q₀ u x) = O (restrictWord Q₁ u x) := by
  refine replace_all O _ _ fun y i => ?_
  unfold restrictWord
  split
  · apply h
  rfl

variable [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    {T : Tilt (Word A m)} {t : ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem test_eq {Y : Finset Site} (w : ↥Y → Word A m) (y : Site → Word A m) :
    event Y w y = if Y.restrict y = w then 1 else 0 := by
  by_cases h : Y.restrict y = w <;> simp [event,MeasureTheory.cylinder,h]

omit [Fintype A] [Nonempty A] in
theorem exposed_full (hV : T.zone ⊆ V) (w : ↥V → Word A m) :
    exposed T t V w = entries T.base V w := by
  rw [← event_mean]
  refine congrArg (Reflect.Readout.expect T.base) (funext fun z => ?_)
  rw [cell,test_eq,outside,sdiff_eq_empty_iff_subset.mpr hV,prod_empty]

omit [Nonempty A] in
theorem observed_subword (hV : T.zone ⊆ V)
    (he : ∀ w : ↥V → Word A m, O (fun i => Q₀ (w i)) = exposed T t V w)
    (hY : Y ⊆ V) (hu : ∑ w, Q₀ w = u) :
    O (restrictWord Q₀ u x) = entries T.base Y x := by
  let f (i : ↥V) (w : Word A m) : ℝ :=
    if hi : i.val ∈ Y then if w = x ⟨i.val,hi⟩ then 1 else 0 else 1
  have hP (i : ↥V) :
      restrictWord Q₀ u x i = ∑ w, f i w • Q₀ w := by
    by_cases hi : i.val ∈ Y
    · simp [restrictWord,f,hi,ite_smul]
    simp [restrictWord,f,hi,hu]
  have hh : ∀ y, event Y x y = ∏ i : ↥V, f i (V.restrict y i) := by
    intro y
    rw [test_eq]
    by_cases hxy : Y.restrict y = x
    · rw [ite_eq_left hxy]
      symm
      refine prod_eq_one fun i _ => ?_
      unfold f
      split
      · rename_i hi
        exact ite_eq_left (congrFun hxy ⟨i.val,hi⟩)
      rfl
    rw [ite_eq_right hxy]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    symm
    refine prod_eq_zero (mem_univ (⟨i.val,hY i.property⟩ : ↥V)) ?_
    exact (dite_eq_left i.property).trans (ite_eq_right hi)
  rw [funext hP,ContinuousMultilinearMap.map_sum,← event_mean,
    expect_word (V := V) (F := fun y => ∏ i, f i (y i)) hh]
  refine sum_congr rfl fun y _ => ?_
  rw [O.map_smul_univ (fun i => f i (y i)) (fun i => Q₀ (y i)),smul_eq_mul,he,
    exposed_full hV,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
