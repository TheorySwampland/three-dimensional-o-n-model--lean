module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff is fixed before taking the limit. Consequently the
retained and discarded angle spaces may both vary with the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance

open Filter
open scoped Topology

theorem tendsto_error {ι : Type*} {l : Filter ι} {X Y : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {p q h : ∀ i, X i → Y i → ℝ} {C : ℝ}
    (hp : ∀ᶠ i in l, ∀ x y, 0 ≤ p i x y)
    (hmass : ∀ᶠ i in l, (∑ x, mass (p i) x) = 1)
    (hq : ∀ᶠ i in l, ∀ x y, 0 ≤ q i x y)
    (hqmass : ∀ᶠ i in l, ∀ x, (∑ y, q i x y) = 1)
    (hac : ∀ᶠ i in l, ∀ x y, 0 < p i x y → 0 < q i x y)
    (hh : ∀ᶠ i in l, ∀ x y, |h i x y| ≤ 1)
    (hKL : ∀ᶠ i in l, entropy (p i) (q i) ≤ C)
    (hr : Tendsto (fun i => rootCost (p i) (q i) (h i)) l (𝓝 0)) :
    Tendsto (fun i => error (p i) (h i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro e he
    filter_upwards [hp] with i hi
    exact he.trans_le (error_nonneg hi)
  · intro ε hε
    let B := max 0 C + 1
    have hB : 0 < B := zero_lt_one.trans_le (le_add_of_nonneg_left (le_max_left 0 C))
    let t := 1 + 16*B/ε
    have ht : 0 < t := by dsimp only [t]; positivity
    let L := Real.exp t
    have hL : 1 < L := Real.one_lt_exp_iff.mpr ht
    have hL' : 0 < L := zero_lt_one.trans hL
    have hsmall : 8*B/Real.log L ≤ ε/2 := by
      rw [show Real.log L = t from Real.log_exp _, div_le_iff₀ ht]
      have he : ε/2 * t = ε/2 + 8*B := by
        dsimp only [t]
        field_simp
        ring
      rw [he]
      linarith only [hε]
    have hroot := (tendsto_order.1 hr).2 (ε/2/L) (div_pos (half_pos hε) hL')
    filter_upwards [hp,hmass,hq,hqmass,hac,hh,hKL,hroot] with i hi hmi hqi hqmi haci hhi hki hri
    have h₁ := bound hi hmi hqi hqmi haci hhi (hki.trans (le_max_right 0 C)) hL
    have h₂ : L * rootCost (p i) (q i) (h i) < ε/2 := by
      rw [mul_comm L]
      exact (lt_div_iff₀ hL').mp hri
    linarith only [h₁, hsmall, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance
