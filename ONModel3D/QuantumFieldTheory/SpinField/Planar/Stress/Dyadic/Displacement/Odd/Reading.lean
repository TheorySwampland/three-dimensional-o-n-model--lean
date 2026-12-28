module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# Odd test functions and large-value tails
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

/-- A bounded Borel reading with inversion parity. The bound itself
does not enter the sixth-moment induction. -/
structure Test (r : ℕ) (X : Observable) (P : Parity := .full) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (box r : Set Site)
  invariant : ∀ O ∈ P.internal, ∀ σ τ : SpinConfiguration 2,
    (∀ x, (τ x).val = O (σ x).val) → X τ = X σ
  odd : ∀ σ, X (σ ∘ P.point) = -X σ

def tail (L : ℝ) (X : Observable) : Observable :=
  fun σ => if L < |X σ| then X σ else 0

def sixth (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) : ℝ :=
  ∫ σ, |X σ| ^ 6 ∂ν.toMeasure

abbrev moment (r : ℕ) (X : Observable) : ℝ := sixth (freeCube (2*r)) X

theorem bounded_pow (hX : IsBoundedObservable X) (n : ℕ) :
    IsBoundedObservable (fun σ => |X σ| ^ n) := by
  obtain ⟨C,hC⟩ := hX.2
  refine ⟨hX.1.abs.pow_const n, C^n, fun σ => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC σ) _

theorem bounded_sum {ι : Type} {S : Finset ι} {F : ι → Observable}
    (hF : ∀ i ∈ S, IsBoundedObservable (F i)) : IsBoundedObservable (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨measurable_const, 0, fun _ => (abs_zero (α := ℝ)).le⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem Test.local (hX : Test r X P) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    InBox ν r X := inBox_bounded ν hX.bounded hX.support

theorem Test.sub (hX : Test r X P) (hY : Test r Y P) : Test r (X - Y) P := by
  refine ⟨hX.bounded.sub hY.bounded, fun _ _ hh =>
    congrArg₂ (· - ·) (hX.support hh) (hY.support hh), ?_, ?_⟩
  · intro O hO σ τ hστ
    exact congrArg₂ (· - ·) (hX.invariant O hO σ τ hστ) (hY.invariant O hO σ τ hστ)
  · intro σ
    simp only [Pi.sub_apply, hX.odd, hY.odd]
    ring

theorem tail_le (L : ℝ) (X : Observable) (σ) : |tail L X σ| ≤ |X σ| := by
  unfold tail
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem Test.high (hX : Test r X P) (L : ℝ) : Test r (tail L X) P := by
  have hT : IsBoundedObservable (tail L X) := by
    obtain ⟨C,hC⟩ := hX.bounded.2
    refine ⟨Measurable.ite (measurableSet_lt measurable_const hX.bounded.1.abs)
      hX.bounded.1 measurable_const, C, fun σ => (tail_le _ _ σ).trans (hC σ)⟩
  refine ⟨hT, ?_, ?_, ?_⟩
  · intro σ τ h
    simp only [tail, hX.support h]
  · intro O hO σ τ h
    simp only [tail, hX.invariant O hO σ τ h]
  · intro σ
    simp only [tail, hX.odd, abs_neg]
    split <;> simp

theorem low_le {L : ℝ} (hL : 0 ≤ L) (X : Observable) (σ) :
    |(X - tail L X) σ| ≤ L := by
  simp only [Pi.sub_apply, tail]
  split
  · simpa using hL
  · rw [sub_zero]
    exact le_of_not_gt (by assumption)

theorem Test.high_moment (hX : Test r X P) (L : ℝ) :
    moment r (tail L X) ≤ moment r X :=
  integral_mono ((bounded_pow (hX.high L).bounded _).integrable _)
    ((bounded_pow hX.bounded _).integrable _)
    fun σ => pow_le_pow_left₀ (abs_nonneg _) (tail_le L X σ) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
