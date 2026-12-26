module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Mass
import Mathlib.Tactic

/-! The density of one set of marked edges together with its original and
fresh draws. A predictable test reads the output at a single node. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}

def density [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph N V E) (Δ C K R : ℝ) (t : E → ℝ) (n : Flow (Side E)) (I : Finset E)
    (x y : World N V E m) : ℝ :=
  Likelihood.mass G Δ t n x * prob C K R n x I * Fill.worldWeight G Δ C R I y

structure Test (rev : Bool) (j : Fin m) (i : Index E) (C R A : ℝ)
    (M : World N V E m → ℝ) (H : Snapshot N V E → ℝ) : Prop where
  measM : Measurable M
  measH : Measurable H
  score : ∀ ω, Good C R ω → |H (now ω (Innovation.node rev j))| ≤ M ω
  range : ∀ ω, Good C R ω → ∀ ω', Good C R ω' → ω.1 = ω'.1 →
    (∀ l, l ≠ i → Clip.column ω.2 l = Clip.column ω'.2 l) → M ω ≤ A * M ω'

variable [Fintype V] [Fintype E] [DecidableEq E] {G : Graph N V E} {t : E → ℝ}

theorem density_nonneg (G : Graph N V E) (hΔ : 0 < Δ) (C K R : ℝ) (t : E → ℝ)
    (n : Flow (Side E)) (I : Finset E) (x y : World N V E m) :
    0 ≤ density G Δ C K R t n I x y :=
  mul_nonneg (mul_nonneg (Likelihood.mass_nonneg G hΔ _ _ _) (prob_nonneg _ _ _ _ _ _))
    (Fill.worldWeight_nonneg _ _ _ _ _ _)

theorem measurable_density (G : Graph N V E) (Δ C K R : ℝ) (t : E → ℝ)
    (n : Flow (Side E)) (I : Finset E) :
    Measurable (Function.uncurry (density (m := m) G Δ C K R t n I)) :=
  (((Likelihood.measurable_mass G Δ t n).mul (measurable_prob C K R n I)).comp
    measurable_fst).mul ((Fill.measurable_worldWeight G m Δ C R I).comp measurable_snd)

theorem prob_ne_zero (h : density G Δ C K R t n I x y ≠ 0) : prob C K R n x I ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem good_of_density [DecidableEq V] (hR : 0 < R)
    (h : density G Δ C K R t n I x y ≠ 0) : Good C R (Fill.replaceWorld G I x y) :=
  good_replace G hR (prob_ne_zero h) (right_ne_zero_of_mul h)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
