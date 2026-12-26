module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Strength

/-! The negative angular derivative of the single-time pressure in centerstep/move.md (3). All coefficients on the right are read at the current angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem slope_speed (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) :
    (∑ e, Arrow.slope (Leaf.src G.u G.v) (Leaf.dst V) (strength G s x) (Leaf.bias t) e *
      speed G s x e) = -(∑ i, rate G t s x i) := by
  rw [Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, rate, U, W, Leaf.terminal_eq, Leaf.central_eq, Leaf.k, Leaf.c,
    speed, strength, Bool.false_eq_true, ↓reduceIte]
  ring

theorem deriv_gain (t : E → ℝ) {s : ℝ} (hs : 0 < s) (x : Snapshot N V E) (θ : ℝ)
    (ha : Leaf.Pos (G.amp (turn G θ x.1) true))
    (hT : Leaf.Pos (G.T (turn G θ x.1) s x.2 true)) :
    HasDerivAt (fun φ => G.gain t s (snapshot G φ x))
      (-(∑ i, rate G t s (snapshot G θ x) i)) θ :=
  (deriv_table (J := fun φ => strength G s (snapshot G φ x))
    (d := speed G s (snapshot G θ x)) (Leaf.src G.u G.v) (Leaf.dst V) (Leaf.bias t)
    (strength_pos G hs (snapshot G θ x) ha hT) (deriv_strength G s x θ ha hT)).congr_deriv
    (slope_speed G t s (snapshot G θ x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
