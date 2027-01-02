module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Joint

/-! Read arbitrary formal tests with the same weighted finite-volume functional. Apply the identity to the four factors in a centered covariance. -/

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

omit [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ X] in
theorem reading_terms (U : ℤ → Reference.Expansion ℕ A X) (j : ℕ) (x : X)
    (g : (↥S → A) → Direction) (d : ℕ) :
    coeff d (Lag.read U 0 j x g) =
      ∑ i ∈ range (d+1), coeff (d-i) (Lag.read U 0 j x (fun a => C (coeff i (g a)))) := by
  rw [Lag.read,map_sum]
  simp_rw [mul_comm (Profile.ray _ x),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Lag.read,map_sum]
  exact sum_congr rfl fun _ _ => by rw [coeff_mul_C,mul_comm]

open Potential.Posterior (crop)

omit [FiniteDimensional ℝ X] in
theorem Displays.signed_read (h : Displays u F k) (Q : Meet.Reading.Sample (Test.tests A) q)
    (x : X) (f : (↥S → A) → Direction) (hi : S ⊆ box n) (hn : n ≤ M)
    (j d : ℕ) (hd : d ≤ k) :
    coeff d (Lag.read (localWords Q.law u) 0 j x f) =
      coeff d (Advance.weighted (Update.average Q.positive M) (fun i => F i x)
        (crop hn (f ∘ project hi))) := by
  rw [reading_terms,Advance.weighted_terms]
  refine sum_congr rfl fun i _ => ?_
  exact h.real_read Q x (fun a => coeff i (f a)) hi hn j (d-i) ((Nat.sub_le ..).trans hd)

theorem coefficient_mul {p p' q q' : Direction}
    (hp : ∀ i ≤ k, coeff i p = coeff i p') (hq : ∀ i ≤ k, coeff i q = coeff i q')
    (n : ℕ) (hn : n ≤ k) :
    coeff n (p*q) = coeff n (p'*q') := by
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun j hj => congrArg₂ (· * ·) (hp j
    ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn)) (hq _ ((Nat.sub_le ..).trans hn))

omit [FiniteDimensional ℝ X] in
theorem Displays.pair (h : Displays u F k) (Q : Meet.Reading.Sample (Test.tests A) q)
    (x : X) (f : (↥S → A) → ℝ) (g : (↥S → A) → Direction) (hi : S ⊆ box n) (hn : n ≤ M)
    (j d : ℕ) (hd : d ≤ k) :
    coeff d (Insert.pair (Lag.read (localWords Q.law u) 0 j x) f g) =
      coeff d (Insert.pair (fun z => Advance.weighted (Update.average Q.positive M)
        (fun i => F i x) (crop hn z)) (f ∘ project hi) (g ∘ project hi)) := by
  have he (a : (↥S → A) → Direction) := h.signed_read Q x a hi hn j
  rw [Insert.pair,Insert.pair,map_sub,map_sub]
  exact congrArg₂ (· - ·)
    (coefficient_mul (he (fun a => g a * C (f a))) (he (fun _ => 1)) d hd)
    (coefficient_mul (he g) (he (fun a => C (f a))) d hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
