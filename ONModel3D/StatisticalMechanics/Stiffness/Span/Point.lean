module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Join
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A site and the representative of one of its bonds, at the price of the
heights at the site, continuity/span.md (3). The neighbour with the largest
height of the other colour gives a bond which is large relative to the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Directional (adjacent)
open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {x y : Site → ℝ} {i : Site} {n : ℕ}

theorem conduct_swap (β : ℝ) (x y : Site → ℝ) : conduct β y x = conduct β x y := by
  funext u v
  rw [conduct, conduct]
  ring

theorem fan_swap (β : ℝ) (x y : Site → ℝ) : fan β y x = fan β x y := by
  funext m u
  simp only [fan, ray, conduct_swap β x y]

theorem weight_swap (β : ℝ) (x y : Site → ℝ) : weight β y x = weight β x y := by
  funext m i
  simp only [weight, hub, shell, fan_swap β x y, conduct_swap β x y,
    add_comm (∑ z ∈ adjacent i, y z)⁻¹]

theorem pick_swap (β : ℝ) (x y : Site → ℝ) : pick β y x = pick β x y := by
  funext m e
  simp only [pick, fan_swap β x y]

theorem energyNear_swap (β : ℝ) (x y : Site → ℝ) : energyNear β y x = energyNear β x y := by
  funext m i u
  simp only [energyNear, conduct_swap β x y]

/-- The constant of the detours at the scale n. -/
def price (n : ℕ) : ℝ := (32 * n) ^ 2 * (12 * (n + 1))

theorem price_nonneg (n : ℕ) : 0 ≤ price n := by rw [price]; positivity

theorem exists_neighbour {C : ℝ} (hy : ∀ z ∈ adjacent i, 0 < y z)
    (h : (∑ z ∈ adjacent i, y z)⁻¹ ≤ C) : ∃ d, (6 * C)⁻¹ ≤ y (i + step d) := by
  have hs : 0 < ∑ z ∈ adjacent i, y z :=
    Finset.sum_pos hy ⟨_, step_adjacent i (0, true)⟩
  have hC : 0 < C := (inv_pos.mpr hs).trans_le h
  by_contra hn
  push Not at hn
  have h1 : ∑ z ∈ adjacent i, y z < ∑ _z ∈ adjacent i, (6 * C)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty ⟨_, step_adjacent i (0, true)⟩ fun z hz => by
      obtain ⟨d, rfl⟩ := adjacent_eq_step hz
      exact hn d
  have h2 : ((adjacent i).card : ℝ) ≤ 6 := by exact_mod_cast Directional.card_adjacent i
  have h3 : ((adjacent i).card : ℝ) * (6 * C)⁻¹ ≤ C⁻¹ :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by rw [mul_inv]; ring)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact absurd (inv_le_of_inv_le₀ hs h) (not_le.mpr (h1.trans_le h3))

/-- The part of the first colour. -/
theorem first_change (hβ : 0 < β) (hn : 4 ≤ n) (hx : ∀ z ∈ move i (box (reach n)), 0 < x z)
    (hy : ∀ z ∈ move i (box (reach n)), 0 < y z) (hx1 : x i ≤ 1) (u : Site → ℝ) (k : Fin 3) :
    x i ^ 2 * (u i - u (pick β x y n (i, k))) ^ 2 ≤
      (12 / β + 2 * price n) * weight β x y n i * energyNear β x y n i u := by
  have hr : reach n = 3 * n + 5 := rfl
  have h4 := margin_eq
  obtain ⟨h0, -, -, -, h1⟩ := weight_parts hβ (by omega) hx hy
  have h0' := zero_lt_one.trans_le h0
  have hw (z) (hz : z ∈ adjacent i) : z ∈ move i (box (reach n)) :=
    adjacent_mem hz (self_mem_window (r := 0)) (by omega)
  have hi : i ∈ move i (box (reach n)) := self_mem_window
  have hxi := hx i hi
  obtain ⟨d, hd⟩ := exists_neighbour (fun z hz => hy z (hw z hz)) h1
  have hz := hw _ (step_adjacent i d)
  have hc (e) (he : e ∈ bondsIn (move i (box (reach n)))) : 0 ≤ conduct β x y e.1 (target e) :=
    ((Shape.wire (Finset.mem_coe.mpr (mem_bondsIn.mp he).1)
      (Finset.mem_coe.mpr (mem_bondsIn.mp he).2)).pos hβ hx hy).le
  let δ := u (i + step d) - u i
  let W := weight β x y n i
  let A := energyNear β x y n i u
  have h2 : conduct β x y i (i + step d) * δ ^ 2 ≤ A := bond_energy hc hi hz u
  have h3 : β * x i * (6 * W)⁻¹ ≤ conduct β x y i (i + step d) := by
    have a1 := mul_le_mul_of_nonneg_left hd (mul_pos hβ hxi).le
    have a2 := mul_nonneg hβ.le (mul_nonneg (hy i hi).le (hx _ hz).le)
    rw [conduct]
    linarith only [a1, a2]
  have h5 : x i ^ 2 * δ ^ 2 ≤ 6 / β * W * A := by
    have a1 := (mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)).trans h2
    have a2 : x i * δ ^ 2 ≤ 6 / β * W * A := by
      have a3 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 6 / β * W)
      refine le_trans (le_of_eq ?_) a3
      have : W ≠ 0 := h0'.ne'
      field_simp
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)) a2
    rw [sq]
    exact mul_le_of_le_one_left hxi.le hx1
  have hf : bondOf i d ∈ near i :=
    bondOf_mem self_mem_window (adjacent_mem (step_adjacent i d) (self_mem_window (r := 0)) (by omega))
  have hk : (i, k) ∈ near i := mem_near.mpr ⟨self_mem_window,
    adjacent_mem (step_adjacent i (k, true)) (self_mem_window (r := 0)) (by omega)⟩
  have h6 := pick_change hβ hn hx hy u hf hk
  let p := pick β x y n (bondOf i d)
  have h7 : (u i - u p) ^ 2 ≤ δ ^ 2 := by
    have hp : p = i ∨ p = i + step d := by
      change pick β x y n (bondOf i d) = i ∨ pick β x y n (bondOf i d) = i + step d
      rw [pick]
      rcases bondOf_ends i d with h | h <;> split_ifs <;> simp only [h.1, h.2, true_or, or_true]
    rcases hp with h | h
    · rw [h, sub_self]
      simpa using sq_nonneg δ
    · rw [h]
      exact le_of_eq (by simp only [δ]; ring)
  have h8 : (u i - u (pick β x y n (i, k))) ^ 2 ≤
      2 * (u i - u p) ^ 2 + 2 * (u p - u (pick β x y n (i, k))) ^ 2 := by
    have := sq_nonneg ((u i - u p) - (u p - u (pick β x y n (i, k))))
    linarith only [this]
  have h9 : x i ^ 2 ≤ 1 := pow_le_one₀ hxi.le hx1
  have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (x i))
  have h11 : x i ^ 2 * (u p - u (pick β x y n (i, k))) ^ 2 ≤ price n * W * A :=
    (mul_le_of_le_one_left (sq_nonneg _) h9).trans h6
  have h12 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (x i))
  calc _ ≤ 2 * (6 / β * W * A) + 2 * (price n * W * A) := by linarith only [h5, h10, h11, h12]
    _ = _ := by ring

/-- A site and the representative of one of its bonds, continuity/span.md (3). -/
theorem point_change (hβ : 0 < β) (hn : 4 ≤ n) (hx : ∀ z ∈ move i (box (reach n)), 0 < x z)
    (hy : ∀ z ∈ move i (box (reach n)), 0 < y z) (hx1 : x i ≤ 1) (hy1 : y i ≤ 1) (u : Site → ℝ)
    (k : Fin 3) : (x i ^ 2 + y i ^ 2) * (u i - u (pick β x y n (i, k))) ^ 2 ≤
      2 * (12 / β + 2 * price n) * weight β x y n i * energyNear β x y n i u := by
  have h1 := first_change hβ hn hx hy hx1 u k
  have h2 := first_change hβ hn hy hx hy1 u k
  rw [pick_swap β x y, weight_swap β x y, energyNear_swap β x y] at h2
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
