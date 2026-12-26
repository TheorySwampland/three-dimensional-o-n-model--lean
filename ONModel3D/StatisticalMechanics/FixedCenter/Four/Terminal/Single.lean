module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Central
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Integral

/-! Multiplying the terminal radius coefficient scales precisely the
selected leaf bond. The resulting partition ratio controls the
exponential of the single-node conditional count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Likelihood (bump bump_apply bump_other)

theorem bump_mul (α T : Side E → ℝ) (i : Side E) :
    bump (fun j => α j * T j) i 1 = fun j => bump α i 1 j * T j := by
  funext j
  by_cases hj : j = i
  · rw [hj, bump_apply, bump_apply, mul_right_comm]
  rw [bump_other hj, bump_other hj]

variable [DecidableEq E]

theorem strength_bump (α T : Side E → ℝ) (s : ℝ) (i : Side E) :
    Leaf.strength (bump α i 1) s T =
      Arrow.scale (Leaf.strength α s T) (Pi.single (Leaf.k i) 1) 1 := by
  funext j
  rcases j with ⟨j, _ | _⟩
  · have he : (j,false) ≠ Leaf.k i := by simp [Leaf.k]
    simp [Leaf.strength, Arrow.scale, Pi.single_eq_of_ne he]
  by_cases hj : j = i
  · subst j
    simp only [Leaf.strength, ↓reduceIte, bump_apply, Arrow.scale, Leaf.k, Pi.single_eq_same,
      mul_one, mul_right_comm]
  have he : (j,true) ≠ Leaf.k i := fun h => hj (congrArg Prod.fst h)
  simp [Leaf.strength, Arrow.scale, Pi.single_eq_of_ne he, bump_other hj]

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem leaf_ratio (u v : E → V) {α T : Side E → ℝ} (ha : 0 ≤ α) (hs : 0 < s)
    (hT : 0 ≤ T) (t : E → ℝ) (i : Side E) :
    Real.exp (Leaf.K u v α t s T i) ≤
      Chain.Z (m := 1) u v (bump (fun j => α j * T j) i 1) (fun a => T a.1/s) t /
        Chain.Z (m := 1) u v (fun j => α j * T j) (fun a => T a.1/s) t := by
  rw [bump_mul, Chain.Z_leaf, Chain.Z_leaf, strength_bump]
  exact exp_mean _ _ (Leaf.strength_nonneg ha hs hT) (Leaf.bias t) (Leaf.k i)

variable (G : Graph N V E) (t : E → ℝ) (i : Side E)

theorem charge_le (hs : 0 < s) (x : Snapshot N V E) :
    charge G t i s x ≤ ratio G t i s (Film.still (G.scatter s x)) := by
  let z := Film.still (G.scatter s x)
  have h : Real.exp (count G t i s x) ≤
      Chain.Z G.u G.v (bump (G.k z true) i 1) (innerRate s z true) t /
        Chain.Z G.u G.v (G.k z true) (innerRate s z true) t := by
    unfold z
    rw [Film.k_still, Film.innerRate_still]
    exact leaf_ratio G.u G.v (α := G.amp x.1 true) (T := G.T x.1 s x.2 true)
      (fun _ => norm_nonneg _) hs (fun _ => norm_nonneg _) t i
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos (G.gain t s x)).le).trans_eq ?_
  have hp := Chain.Z_pos G.u G.v (Lifted.k_nonneg G z true) (Lifted.rate_nonneg hs z true) t
  rw [Lifted.exp_gain G t hs, Graph.ratio, Chain.ratio, div_mul_eq_mul_div,
    mul_div_cancel₀ _ hp.ne']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
