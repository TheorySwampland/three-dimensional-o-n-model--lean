module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Event
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Under the physical tilt the unshifted trajectory and central
modulus retain Gaussian tails, uniformly in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Four.Stream Window

private theorem square_root_tail {p c L : ℝ} (D : ℝ)
    (h : p ≤ 4 * Real.exp (-c*L^2)) :
    √D * √p ≤ 2 * √D * Real.exp (-(c/2)*L^2) := by
  have he : 4 * Real.exp (-c*L^2) = (2 * Real.exp (-(c/2)*L^2))^2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    ring_nf
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg D)).trans_eq
    (by rw [Real.sqrt_sq (by positivity)]; ring)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}
  {m : ℕ} {Δ b L : ℝ} {e : E}

theorem center_tail (h : Radial.Control G t m Δ e)
    (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (hL : 0 ≤ L) (p : Bool) :
    (Tilted.law G t m Δ).real {ω | L ≤ ‖ω.1.2 (e,p)‖} ≤
      2 * √(Buffer.constant G.β) * Real.exp (-(Outside.decay G.β/2)*L^2) := by
  have ha : MeasurableSet {x : Sample m | L ≤ ‖x.1 p‖} :=
    measurableSet_le measurable_const ((measurable_pi_apply p).comp measurable_fst).norm
  have hu := radial_event h hs ha fun x y hxy => by
    simp only [Set.mem_ofPred_eq, hxy.1 p]
  refine hu.trans (square_root_tail _ ?_)
  exact (Buffer.center_tail m Δ G.pos hL p).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)

theorem tail (h : Radial.Control G t m Δ e) (hb : 0 < b)
    (hm : (m:ℝ)*Δ ≤ b) (hs : b ≤ Buffer.threshold G.β) (hL : 0 ≤ L) (i : Arm) :
    (Tilted.law G t m Δ).real {ω | ∃ j, L*√b ≤ ‖(G.path Δ ω).2 ((e,i.1),i.2) j - 1‖} ≤
      2 * √(Buffer.constant G.β) * Real.exp (-(Outside.decay G.β/2)*L^2) := by
  have hs' : MeasurableSet {z : Fin m → ℂ | ∃ j, L * √b ≤ ‖z j - 1‖} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j).sub_const 1).norm)
  exact (path_event h (hm.trans hs) hs' i).trans
    (square_root_tail _ (Buffer.leaf_tail G.β h.size hb hm hL i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
