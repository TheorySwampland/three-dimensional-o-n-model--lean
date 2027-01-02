module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Scaled
import Mathlib.Tactic.Ring

/-! Bound all individual inverse references at once without requiring the physical mark amplitude to be at most one. -/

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

open Meet.Taylor (table)
open Actual.Ancestor.Insert (Measures rows)
open Survey (Index)

variable (z : ℝ) (a : Fin 2 → A → ℝ)
    (ha : ∀ i x, |a i x| ≤ 1) {d b : ℕ} {D B : ℝ}
    (w : List Signal.Mark)

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem pair_scale :
    pairTest (scaled z a) d = fun v => z^2 * pairTest a d v := by
  funext v
  rw [pairTest,pairTest,scaled,scaled]
  ring

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
include ha in
theorem pair_test (v : ↥(pairSites d) → A) : |pairTest a d v| ≤ 1 := by
  rw [pairTest,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ha _ _)).trans (ha _ _)

include ha in
omit [FiniteDimensional ℝ X] in
theorem inverse_leg (h : Displays u F k)
    (Q : Meet.Reading.Sample (Test.tests A) q) (x : X)
    (hi : pairSites d ⊆ box n) (hn : n ≤ M)
    (hp : Measures (table q Q.positive (box n)) k b B
      (rows Q.positive (fun i => F i x) hn))
    (h₀ : 0 < Meet.Mixing.mean q (pairSites d) (pairTest (scaled z a) d))
    (hD : (Real.sqrt (Meet.Mixing.mean q (pairSites d) (pairTest (scaled z a) d)))⁻¹ ≤ D) :
    testNorm k 1 (reciprocal (Profile.test (localWords Q.law u) 0 0
      (pairTest (scaled z a) d)) x) ≤ fee k (z^2*B) D := by
  apply inverse_bound x (Profile.test_graded _ _ _ _)
  · rwa [local_base]
  · rwa [local_base]
  rw [pair_scale,scaled_test,test_scale,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (h.test Q x (pairTest a d) (pair_test a ha) hi hn hp) (sq_nonneg _)

include ha in
omit [FiniteDimensional ℝ X] in
theorem normalized_product (h : Displays u F k)
    (Q : Meet.Reading.Sample (Test.tests A) q) (x : X) (hn : n ≤ M)
    (hp : Measures (table q Q.positive (box n)) k b B
      (rows Q.positive (fun i => F i x) hn))
    (he : ∀ i : Index w, let d := (w.get i).2.1
      pairSites d ⊆ box n ∧
        0 < Meet.Mixing.mean q (pairSites d) (pairTest (scaled z a) d) ∧
        (Real.sqrt (Meet.Mixing.mean q (pairSites d) (pairTest (scaled z a) d)))⁻¹ ≤ D) :
    testNorm k 1 (C (z ^ w.length) * Lag.normalize (scaled z a) (localWords Q.law u) 0 0 w x) ≤
      |z| ^ w.length * (fee k (z^2*B) D)^w.length := by
  rw [test_scale,abs_pow,Lag.normalize]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) _)
  have hi (i : Index w) := inverse_leg z a ha h Q x (he i).1 hn hp (he i).2.1 (he i).2.2
  simpa only [prod_const,card_univ,Index,Fintype.card_fin,Nat.cast_zero,neg_zero] using!
    WordJet.prod_le (test_one k 1).le univ
      (fun i : Index w => reciprocal (Profile.test (localWords Q.law u) 0 0
        (pairTest (scaled z a) (w.get i).2.1)) x)
      (B := fun _ => fee k (z^2*B) D) (fun i _ => hi i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
