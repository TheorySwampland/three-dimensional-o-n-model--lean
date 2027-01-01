module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Splice.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Shift

/-! The conditional average on a word border stays bounded and reproduces every spliced pairing with an exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {V W S : Finset Site}

theorem border_bound (hp : Strict p) {F : LettersOn A W → ℝ} (hf : ∀ x, |F x| ≤ 1)
    (z : LettersOn A (W \ S)) : |border p W S F z| ≤ 1 := by
  have hz := Meet.Reading.fiber p.toMeasure (sdiff_subset : W \ S ⊆ W) z
  change (∑ y : LettersOn A W with project sdiff_subset y = z, entries p W y) =
    entries p (W \ S) z at hz
  calc
    _ ≤ ∑ y : LettersOn A W with project sdiff_subset y = z, |Carrier.inside p W S y * F y| :=
      abs_sum_le_sum_abs _ _
    _ ≤ (∑ y : LettersOn A W with project sdiff_subset y = z, entries p W y) /
        entries p (W \ S) z := by
      rw [sum_div]
      refine sum_le_sum fun y hy => ?_
      have h : 0 < Carrier.inside p W S y := div_pos (hp _ _) (hp _ _)
      rw [abs_mul, abs_of_pos h]
      exact (mul_le_of_le_one_right h.le (hf y)).trans_eq (by rw [Carrier.inside,(mem_filter.mp hy).2])
    _ = 1 := by rw [hz,div_self (hp _ _).ne']

theorem splice_mean (h : W ⊆ V) (hs : S ⊆ W) (p : Letters A)
    (F : LettersOn A W → ℝ) (G : LettersOn A (V \ S) → ℝ) :
    (∑ x, splice p h S x * (F (project h x) * G (project sdiff_subset x))) =
      mean p V (fun x => border p W S F (project sdiff_subset (project h x)) *
        G (project sdiff_subset x)) := by
  let hd := sdiff_subset_sdiff h (Subset.refl S)
  let f := fun z => border p W S F (project hd z) * G z
  refine (Carrier.splice_sum h hs p (fun y z => F y * G z)).trans ?_
  refine Eq.trans ?_ (Chain.Scale.Report.Gain.Trace.entries_project p sdiff_subset f).symm
  refine sum_congr rfl fun z _ => congrArg (entries p _ z * ·) ?_
  simp only [f,border,← mul_assoc,← sum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
