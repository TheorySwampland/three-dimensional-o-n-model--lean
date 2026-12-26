module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Cost
import Mathlib.Tactic

/-! Single-edge comparison of the logarithm of the radial weight,
including the exterior exchange of the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

open scoped InnerProductSpace

private theorem bool_sum {f g : Bool → ℝ} {r : ℝ} (h : ∀ l, f l ≤ g l + r) :
    ∑ l, f l ≤ (∑ l, g l) + 2 * r := by
  simpa only [Fintype.sum_bool, add_assoc, two_mul, add_left_comm, add_comm] using
    add_le_add (h true) (h false)

omit [DecidableEq V] [DecidableEq E] in
theorem exterior_le (G : Graph N V E) (σ τ : V → Spin N) (e : E) :
    G.exterior σ e ≤ G.exterior τ e + 10 * G.β := by
  have hβ := G.pos.le
  have hi (x : V → Spin N) :
      |⟪(x (G.u e)).val, (x (G.v e)).val⟫_ℝ| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere, mul_one] using
      abs_real_inner_le_norm (x (G.u e)).val (x (G.v e)).val
  let W (x : V → Spin N) (l : Bool) := G.β * ‖G.A x (G.u e) l + G.A x (G.v e) l‖ ^ 2 / 2
  have hw (l : Bool) : W τ l ≤ W σ l + 2 * G.β := by
    have hu : ‖G.A τ (G.u e) l + G.A τ (G.v e) l‖ ≤ 2 := by
      exact (norm_add_le _ _).trans ((add_le_add (norm_A _ _ _ _) (norm_A _ _ _ _)).trans_eq
        (by norm_num))
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hβ
    have hp : 0 ≤ W σ l := by unfold W; positivity
    unfold W at *
    linarith only [hb, hp]
  have h := bool_sum hw
  unfold W at h
  unfold Stream.Graph.exterior
  linarith only [h, hβ, mul_le_mul_of_nonneg_left (abs_le.mp (hi σ)).2 hβ,
    mul_le_mul_of_nonneg_left (abs_le.mp (hi τ)).1 hβ]

theorem radialCost_le (G : Graph N V E) (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
    (X : Finset V) (hp : Positive p) (hg : Good s L Y p) {e : E} (he : e ∈ Y) :
    G.radialCost s p e ≤ G.radialCost s (change G s L X Y p) e + cost G.β := by
  let q := change G s L X Y p
  let W (x : Profile N V E) (l : Bool) :=
    x.1.2 (e,l) ^ 2 / (2 * G.β) +
      (∑ o, (x.2 ((e,o),l) ^ 2 + 1) / (2 * s)) + ∑ o, s * G.α x l (e,o) ^ 2 / 2
  have hw (l : Bool) : W q l ≤ W p l + (2 / G.β + 32) := by
    have h1 := center_loss G hL X hg he l
    have h2 := bool_sum (tip_loss G hs hs' hL X hp hg he l)
    have h3 := bool_sum (drift_loss G hs hs' hL X hp hg he l)
    unfold W q
    linarith only [h1,h2,h3]
  have h := bool_sum hw
  change G.exterior p.1.1 e - (∑ l, W p l) ≤
    G.exterior q.1.1 e - (∑ l, W q l) + cost G.β
  unfold cost
  rw [show 4 / G.β = 2 * (2 / G.β) by ring]
  linarith only [h, exterior_le G p.1.1 q.1.1 e]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
