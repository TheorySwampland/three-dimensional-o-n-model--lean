module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Payment

/-! Recover a real two-point jet and its base from the same table as the signed insertion, on every available support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Filter PowerSeries WordJet Reference Actual Actual.Ancestor
open Meet.Reading (positive project)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {t j n M k : ℕ} {q : Letters A} {S : Finset Site}
    {F : ℕ → X → Reverse.Row A M} {u : Row (Test.tests A) X}
    {Q : Meet.Reading.Sample (Test.tests A) q}

open Actual.Ancestor.Insert (Measures rows)
open Meet.Taylor (table)

omit [FiniteDimensional ℝ X] in
theorem local_base (Q : Meet.Reading.Sample (Test.tests A) q) (u : Row (Test.tests A) X)
    (f : (↥S → A) → ℝ) :
    Profile.base (Profile.test (localWords Q.law u) 0 0 f) = Meet.Mixing.mean q S f := by
  rw [Profile.base,Profile.test_zero,Meet.Mixing.mean]
  refine sum_congr rfl fun z _ => ?_
  change f z * ((Test.tests A).cylinders.entry S z (u.law Q.law 0 _)) = _
  rw [Row.law_zero,Meet.Reading.Tests.entry,Q.law_word,mul_comm]

omit [FiniteDimensional ℝ X] in
theorem Displays.test (h : Displays u F k)
    (Q : Meet.Reading.Sample (Test.tests A) q) (x : X)
    (f : (↥S → A) → ℝ) (hf : ∀ z, |f z| ≤ 1) (hi : S ⊆ box n) (hn : n ≤ M)
    {b : ℕ} {B : ℝ}
    (hp : Measures (table q Q.positive (box n)) k b B
      (rows Q.positive (fun i => F i x) hn)) :
    testNorm k 1 (Profile.test (localWords Q.law u) 0 0 f x) ≤ B := by
  have he : Profile.test (localWords Q.law u) 0 0 f x =
      Lag.read (localWords Q.law u) 0 0 x (fun z => C (f z)) := by
    simp only [Lag.read,Profile.test,Nat.cast_zero,neg_zero,mul_comm (C _)]
  rw [he]
  have hc := hp (Insert.test_bound _ k b (f := f ∘ project hi) (fun _ => hf _))
  rw [Insert.rows_read,mul_one] at hc
  refine le_trans (le_of_eq ?_) hc
  simp only [testNorm,radius_eq]
  refine sum_congr rfl fun i hi' => ?_
  rw [h.real_read Q x f hi hn 0 i (mem_range_succ_iff.mp hi')]
  rfl

omit [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ X] in
theorem scaled_test (U : ℤ → Reference.Expansion ℕ A X) (a : ℝ) (x : X)
    (f : (↥S → A) → ℝ) :
    Profile.test U 0 0 (fun z => a * f z) x = C a * Profile.test U 0 0 f x := by
  rw [Profile.test,Profile.test,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
