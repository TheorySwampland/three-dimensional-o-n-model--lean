module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Reading

/-! Exact four-word expansion of the angular rate at every sample, with vanishing shifted contribution when the endpoint is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem rate_eq (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) (i : Side E) :
    rate G t s x i =
      ∑ p, ∑ k, coeff G t s p k x i * Word.observe G s (word G p k i) x := by
  rw [rate,spinRate_eq G s]
  rcases (show 0 ≤ G.T x.1 s x.2 true i from norm_nonneg _).eq_or_lt with h | h
  · simp only [Fintype.sum_bool, coeff, Bool.false_eq_true, ↓reduceIte, ← h,
      div_zero, mul_zero, zero_mul]
    ring
  rw [leafRate_eq G s x i h]
  simp only [Fintype.sum_bool, coeff, Bool.false_eq_true, ↓reduceIte]
  ring

theorem rate_record (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) (i : Side E) :
    rate G t s x i =
      ∑ p, ∑ k, weight G t s p k (View.record G s x) i * Word.observe G s (word G p k i) x := by
  simp_rw [weight_record]
  exact rate_eq G t s x i

theorem total_eq (t : E → ℝ) (s θ : ℝ) (x : Snapshot N V E) :
    Swing.total G t s θ x =
      ∑ p, ∑ k, ∑ i, coeff G t s p k (snapshot G θ x) i *
        Word.observe G s (word G p k i) (snapshot G θ x) := by
  simp only [Swing.total, rate_eq]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem deriv_gain (t : E → ℝ) {s : ℝ} (hs : 0 < s) (x : Snapshot N V E) (θ : ℝ)
    (ha : Leaf.Pos (G.amp (turn G θ x.1) true))
    (hT : Leaf.Pos (G.T (turn G θ x.1) s x.2 true)) :
    HasDerivAt (fun φ => G.gain t s (snapshot G φ x))
      (-(∑ p, ∑ k, ∑ i, coeff G t s p k (snapshot G θ x) i *
        Word.observe G s (word G p k i) (snapshot G θ x))) θ := by
  rw [← total_eq]
  exact Rotation.deriv_gain G t hs x θ ha hT

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
