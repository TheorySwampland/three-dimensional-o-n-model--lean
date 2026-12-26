module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Cancel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Seat

/-! From the three signed coefficients to the uniform per-order bound of
nullcone/diagram.md (9). The hypothesis on the two-mark term allows a bounded multiple
of the unperturbed matching sum for a pair of contracted double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Polynomial Selector.Circle

variable {ι : Type} [LinearOrder ι] [Fintype ι] {s : Finset ι}
  {W : (ι ×ₗ Bool) → (ι ×ₗ Bool) → ℝ} {H : (ι ×ₗ Bool) → ℝ} {K γ : ℝ}
  {U : Finset ι → ℝ}

def scale (n : ℕ) : ℝ := 2 * √n

theorem scale_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale n := by
  have h1 : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold scale
  linarith

/-- The product of the label weight and the ratio for one new seat. -/
def linear (W : (ι ×ₗ Bool) → (ι ×ₗ Bool) → ℝ) (H : (ι ×ₗ Bool) → ℝ)
    (s : Finset ι) (γ : ℝ) (u : ι) : ℝ := γ * ratio W H (seats s ∅) (extra u)

structure Model (W : (ι ×ₗ Bool) → (ι ×ₗ Bool) → ℝ) (H : (ι ×ₗ Bool) → ℝ)
    (s : Finset ι) (K γ : ℝ) (U : Finset ι → ℝ) : Prop where
  size : 1 ≤ s.card
  costs : Range W H (seats s s) (scale s.card) K
  factor : |γ| ≤ K
  zero : |U ∅ - matching W H (seats s ∅)| ≤ accuracy (K ^ 2 * scale s.card)
  one : ∀ u ∈ s, |U {u} - γ * matching W H (seats s {u})| ≤ accuracy (K ^ 2 * scale s.card)
  two : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
    |U {u, v} - γ ^ 2 * matching W H (seats s {u, v})| ≤ K * matching W H (seats s ∅)

namespace Model
variable (h : Model W H s K γ U)
include h

theorem match_bounds : 1 ≤ matching W H (seats s ∅) ∧
    matching W H (seats s ∅) ≤ (K * scale s.card) ^ s.card := by
  have h1 := h.costs.product_bounds (seats_subset (empty_subset _))
  rw [card_seats, card_empty, Nat.add_zero] at h1
  exact ⟨(one_le_pow₀ (scale_one h.size)).trans h1.1, h1.2⟩

theorem scale_nonneg : 0 ≤ K ^ 2 * scale s.card :=
  mul_nonneg (sq_nonneg _) (zero_le_one.trans (scale_one h.size))

theorem leading_pos : 1 / 2 ≤ U ∅ := (leading h.scale_nonneg h.match_bounds.1 h.zero).1

theorem linear_le {u : ι} (hu : u ∈ s) : |linear W H s γ u| ≤ K ^ 2 * scale s.card := by
  have h1 := h.costs.cost (seats_subset (empty_subset _)) (u := extra u)
    (by simpa [mem_seats, extra] using hu) (by simp [mem_seats, extra])
  rw [linear, abs_mul, abs_of_pos (h.costs.pos.trans_le h1.1), sq, mul_assoc]
  exact mul_le_mul h.factor h1.2 (h.costs.pos.le.trans h1.1) (zero_le_one.trans h.costs.large)

theorem one_le {u : ι} (hu : u ∈ s) :
    |U {u} - linear W H s γ u * matching W H (seats s ∅)| ≤ accuracy (K ^ 2 * scale s.card) := by
  have h1 := h.one u hu
  rw [show ({u} : Finset ι) = insert u ∅ from rfl, seats_extra,
    h.costs.extend (seats_subset (empty_subset _)), ← mul_assoc] at h1
  exact h1

theorem pair_le {u v : ι} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    |U {u, v} - linear W H s γ u * linear W H s γ v * matching W H (seats s ∅)| ≤
      (K + 2 * K ^ 3) * matching W H (seats s ∅) := by
  have hs : seats s ∅ ⊆ seats s s := seats_subset (empty_subset _)
  have hm := h.costs.positive hs
  have h1 := h.costs.twice hs (u := extra u) (v := extra v)
    (by simpa [mem_seats, extra] using hu) (by simpa [mem_seats, extra] using hv)
    (by simp [mem_seats, extra]) (by simp [mem_seats, extra]) (by simpa [extra] using hne)
  let M := matching W H (seats s ∅)
  let P := matching W H (seats s {u, v})
  have h2 : |γ ^ 2 * P - linear W H s γ u * linear W H s γ v * M| ≤ 2 * K ^ 3 * M := by
    have h3 : P = matching W H (insert (extra u) (insert (extra v) (seats s ∅))) := by
      unfold P
      rw [seats_extra, show ({v} : Finset ι) = insert v ∅ from rfl, seats_extra]
    rw [← h3] at h1
    have h4 : 0 < M := hm
    have h5 := mul_le_mul (show γ ^ 2 ≤ K ^ 2 by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.factor 2) h1
      (abs_nonneg _) (sq_nonneg _)
    rw [show γ ^ 2 * P - linear W H s γ u * linear W H s γ v * M =
      γ ^ 2 * (P / M - ratio W H (seats s ∅) (extra u) * ratio W H (seats s ∅) (extra v)) * M by
      unfold linear; field_simp, abs_mul, abs_mul, abs_of_pos h4, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right h5 h4.le).trans_eq (by ring)
  refine (abs_sub_le _ (γ ^ 2 * P) _).trans ((add_le_add (h.two u hu v hv hne) h2).trans_eq ?_)
  exact (add_mul _ _ _).symm

end Model

/-- Diagonal and off-diagonal contributions to the square sum, respectively. -/
def diagonal (K : ℝ) : ℝ := 4 * (K ^ 2 + 1) ^ 2

def residual (K : ℝ) : ℝ := 2 * (K + 2 * K ^ 3) + 3

def cost (K : ℝ) : ℝ := 4 * K * √(diagonal K + 2 * residual K)

theorem cost_pos (hK : 1 ≤ K) : 0 < cost K := by
  unfold cost diagonal residual
  positivity

theorem Model.top (h : Model W H s K γ U) {p : ℝ[X]} (hi : Initial p s U)
    (hd : p.natDegree ≤ s.card) (hst : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) :
    |p.coeff s.card| ≤ cost K ^ s.card * (s.card : ℝ) ^ s.card := by
  have hk := h.costs.large
  have hu : 0 < U ∅ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le h.leading_pos
  have ha := h.scale_nonneg
  have hr := scale_one h.size
  refine hi.top h.size hd hst hu.ne' (A := diagonal K) (B := residual K) (C := 4 * K)
    (by unfold diagonal; positivity) (by unfold residual; positivity) ?_ ?_ ?_
  · obtain ⟨_, _, hl⟩ := leading ha h.match_bounds.1 h.zero
    rw [abs_of_pos hu]
    have h1 : (2 : ℝ) ≤ 2 ^ s.card :=
      (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ one_le_two h.size)
    have h2 : 4 * K * √s.card = 2 * (K * scale s.card) := by unfold scale; ring
    rw [h2, mul_pow]
    exact hl.trans (mul_le_mul h1 h.match_bounds.2 (by linarith [h.match_bounds.1]) (by positivity))
  · intro u hmem
    obtain ⟨_, h1⟩ := first_error ha h.match_bounds.1 h.zero (h.linear_le hmem) (h.one_le hmem)
    have h2 : K ^ 2 * scale s.card + 1 ≤ (K ^ 2 + 1) * scale s.card := by linarith
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h1.trans
      (mul_le_mul_of_nonneg_right h2 hu.le)) 2).trans_eq ?_
    rw [mul_pow, mul_pow, scale, mul_pow, Real.sq_sqrt (by positivity), diagonal]
    ring
  · intro u hu' v hv' hne
    exact cancel_pair ha (by positivity : 0 ≤ K + 2 * K ^ 3)
      h.match_bounds.1 h.zero (h.linear_le hu') (h.linear_le hv')
      (h.one_le hu') (h.one_le hv') (h.pair_le hu' hv' hne)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
