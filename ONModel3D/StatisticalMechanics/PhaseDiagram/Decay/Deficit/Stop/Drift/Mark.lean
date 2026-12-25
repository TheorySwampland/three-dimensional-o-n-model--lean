module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Static
import Mathlib.Algebra.Order.Star.Real

/-! The fixed cuts for a single marked static matrix, with the equal-time refinement of the
remainder included. This gives the second alternative of `Cut.drift_term` and `Cut.twin_term`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten Low
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (within)

variable {V C n : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype n] [DecidableEq n] {K m R M : ℕ}

/-- The square root of the product of the mark and the cell bounds. -/
def staticPrice (l a b : ℝ) : ℝ := √(√2 * √l * b * (√2 * √l * (2*a)))

theorem static_divided (step : V × Fin m ≃ Fin K) (H : V → Fin (R+1)) (hK : K ≤ m^2)
    (hm : 0 < m) {w : Fin K → ℝ} {l γ : ℝ} (hl : 0 ≤ l) (hw : ∀ k, w k ^ 2 ≤ l / m)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/4) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hT : ∀ k : ℕ, 2^k ≤ R+1 → phaseCharge T (faceCell H k) ≤ a * ((2:ℝ)^k)^(-γ))
    (I : C → Prop) (hb : root (fun u => norm 4 (keep (fun _ y => I y) (T u))) ≤ b)
    (hM : 0 < M) :
    ∑ t, norm 4 (within Fin.val (part K (refined (divide step H) K M) t)
      (keep (fun _ x => I (p x)) (phaseRows step w τ e c p T))) ^ 4 ≤
        (staticPrice l a b * (M:ℝ)^(-(γ/2))) ^ 4 := by
  let X := phaseRows step w τ e c p T
  let Y := keep (fun (_ : Fin K) x => I (p x)) X
  let D := √2 * √l
  have hD : 0 ≤ D := by positivity
  have hb0 := (root_nonneg _).trans hb
  have hY : norm 4 Y ≤ D * b := by
    rw [show Y = phaseRows step w τ e c p (fun u => keep (fun _ y => I y) (T u)) from
      keep_phaseRows step w τ e c p T (fun _ y => I y)]
    exact (phaseRows_four step hl hw τ e c p hc _).trans (mul_le_mul_of_nonneg_left hb hD)
  refine (part_fixed Fin.val (g := divide step H M) (fun _ _ h => (refined_eq h).1) Y).trans ?_
  have h1 := (part_four (K := K) Fin.val (divide step H M) Y).trans
    (pow_le_pow_left₀ (norm_nonneg 4 _) hY 4)
  have h2 := (part_mark (divide step H M) (fun x => I (p x)) X).trans
    (static_total step H hK hm hl hw hγ hγ' τ e c p hc T ha hT hM)
  refine (fourth_interpolate (by positivity) (by positivity) (le_min h1 h2)).trans_eq ?_
  have h3 : ((M:ℝ)^(-(γ/2)))^2 = (M:ℝ)^(-γ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  congr 1
  rw [staticPrice, ← Real.sqrt_sq (show 0 ≤ (M:ℝ)^(-(γ/2)) by positivity), h3,
    ← Real.sqrt_mul (show 0 ≤ √2 * √l * b * (√2 * √l * (2*a)) by positivity)]
  simp only [D]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
