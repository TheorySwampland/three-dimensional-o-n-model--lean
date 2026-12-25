module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Drift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The fourth sums over the cells of a slot: Minkowski's inequality, the exchange with the
mean over the phases, and the bound by a largest cell and the square sum, in moments. See
positive/pinch.md, the notation and (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Finset Schatten

variable {τ : Type} [Fintype τ] {m : ℕ}

/-- The fourth sum. -/
def quad (x : τ → ℝ) : ℝ := (∑ t, |x t| ^ (4:ℝ)) ^ (1/4:ℝ)

theorem quad_nonneg (x : τ → ℝ) : 0 ≤ quad x :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem quad_pow (x : τ → ℝ) : quad x ^ 4 = ∑ t, x t ^ 4 := by
  have h0 : 0 ≤ ∑ t, |x t| ^ (4:ℝ) := sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [quad, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num
  exact sum_congr rfl fun t _ => (even_two_mul 2).pow_abs (x t)

theorem quad_add_le (x y : τ → ℝ) : quad (fun t => x t + y t) ≤ quad x + quad y :=
  Real.Lp_add_le univ x y (by norm_num)

theorem quad_le {x : τ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∑ t, x t ^ 4 ≤ a ^ 4) : quad x ≤ a :=
  le_of_pow_le_pow_left₀ four_ne_zero ha (by rw [quad_pow]; exact h)

theorem quad_mono {x y : τ → ℝ} (hx : ∀ t, 0 ≤ x t) (h : ∀ t, x t ≤ y t) : quad x ≤ quad y :=
  quad_le (quad_nonneg y) (by
    rw [quad_pow]
    exact sum_le_sum fun t _ => pow_le_pow_left₀ (hx t) (h t) 4)

theorem quad_smul {c : ℝ} (hc : 0 ≤ c) (x : τ → ℝ) : quad (fun t => c * x t) = c * quad x := by
  refine (pow_left_inj₀ (quad_nonneg _) (mul_nonneg hc (quad_nonneg x)) four_ne_zero).mp ?_
  rw [mul_pow, quad_pow, quad_pow, mul_sum]
  exact sum_congr rfl fun t _ => mul_pow _ _ _

/-- One term is at most the fourth sum. -/
theorem le_quad (x : τ → ℝ) (t : τ) : x t ≤ quad x := by
  refine (le_abs_self _).trans (le_of_pow_le_pow_left₀ four_ne_zero (quad_nonneg x) ?_)
  rw [quad_pow, show |x t| ^ 4 = x t ^ 4 from (even_two_mul 2).pow_abs (x t)]
  exact single_le_sum (f := fun t => x t ^ 4) (fun t _ => (even_two_mul 2).pow_nonneg (x t))
    (mem_univ t)

/-- A bound of the terms and the square sum pay for the fourth sum. -/
theorem quad_le_two {x : τ → ℝ} {M S : ℝ} (hx : ∀ t, 0 ≤ x t) (hM : ∀ t, x t ≤ M) (hM0 : 0 ≤ M)
    (hS : 0 ≤ S) (h : ∑ t, x t ^ 2 ≤ S ^ 2) {η : ℝ} (hη : 0 < η) : quad x ≤ η * M + S / η := by
  have h1 : ∑ t, x t ^ 4 ≤ M^2 * S^2 := by
    calc ∑ t, x t ^ 4 ≤ ∑ t, M^2 * x t ^ 2 := sum_le_sum fun t _ => by
          have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx t) (hM t) 2) (sq_nonneg (x t))
          calc x t ^ 4 = x t ^ 2 * x t ^ 2 := by ring
            _ ≤ _ := h2
      _ = M^2 * ∑ t, x t ^ 2 := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg M)
  have h3 : 0 ≤ S / η := div_nonneg hS hη.le
  have h4 : 0 ≤ η * M := mul_nonneg hη.le hM0
  have h5 : η * M * (S / η) = M * S := by field_simp
  refine quad_le (add_nonneg h4 h3) (h1.trans ?_)
  have h6 : M * S ≤ (η * M + S / η)^2 := by nlinarith [sq_nonneg (η * M), sq_nonneg (S / η)]
  have h7 := pow_le_pow_left₀ (mul_nonneg hM0 hS) h6 2
  calc M^2 * S^2 = (M*S)^2 := by ring
    _ ≤ _ := h7
    _ = _ := by ring

/-- The mean over the phases may be taken inside the fourth sum. -/
theorem quad_root_le (X : Fin m → τ → ℝ) :
    quad (fun t => root fun u => X u t) ≤ root fun u => quad (X u) := by
  let y : τ → ℝ := fun t => (∑ u, X u t ^ 2) / m
  let Y := √(∑ t, y t ^ 2)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y^2 = ∑ t, y t ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 (u : Fin m) : ∑ t, X u t ^ 2 * y t ≤ quad (X u) ^ 2 * Y := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    rw [mul_pow, hY2, ← pow_mul, quad_pow]
    congr 1
    exact sum_congr rfl fun t _ => by ring
  have h2 : Y^2 ≤ (∑ u, quad (X u) ^ 2) / m * Y := by
    calc Y^2 = (∑ u, ∑ t, X u t ^ 2 * y t) / m := by
          rw [hY2, sum_comm, sum_div]
          refine sum_congr rfl fun t _ => ?_
          rw [← sum_mul]
          simp only [y]; ring
      _ ≤ (∑ u, quad (X u) ^ 2 * Y) / m := div_le_div_of_nonneg_right (sum_le_sum fun u _ => h1 u) hm
      _ = _ := by rw [← sum_mul]; ring
  have h3 : Y ≤ (∑ u, quad (X u) ^ 2) / m := by
    rcases hY.eq_or_lt with h | h
    · rw [← h]; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hm
    · rw [sq] at h2; exact le_of_mul_le_mul_right h2 h
  refine quad_le (root_nonneg _) ?_
  rw [show 4 = 2*2 from rfl, pow_mul, root_sq]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ hY h3 2)
  rw [hY2]
  exact sum_congr rfl fun t _ => by rw [pow_mul, root_sq]

/-- The fourth sums in moments: the largest cell costs the power `1 / (4 r)` of their number. -/
theorem moment_quad {Ω : Type} [Fintype Ω] (T : Schatten.Tree Ω) {r : ℕ} (hr : 1 ≤ r) {x : τ → Ω → ℝ}
    {S : Ω → ℝ} {a b : ℝ} (hx : ∀ t ω, 0 ≤ x t ω) (hS : ∀ ω, 0 ≤ S ω)
    (h : ∀ ω, ∑ t, x t ω ^ 2 ≤ S ω ^ 2) (ha : 0 < a) (hb : 0 < b)
    (hxa : ∀ t, T.moment (4*r) (x t) ≤ a) (hSb : T.moment (4*r) S ≤ b) :
    T.moment (4*r) (fun ω => quad fun t => x t ω) ≤
      2 * √((Fintype.card τ : ℝ) ^ (1/(4*r):ℝ) * a * b) := by
  have hr' : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr0 : (0:ℝ) < 4*r := by linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have h1 (ω : Ω) : quad (fun t => x t ω) = 0 := le_antisymm (quad_le le_rfl (by simp)) (quad_nonneg _)
    simp only [h1, T.moment_zero hr0]
    positivity
  let N : ℝ := (Fintype.card τ : ℝ) ^ (1/(4*r):ℝ)
  have hc : (0:ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hN : 0 < N := Real.rpow_pos_of_pos hc _
  let Y : Ω → ℝ := fun ω => (∑ t, |x t ω| ^ (4*r:ℝ)) ^ (1/(4*r):ℝ)
  have hs (ω : Ω) : 0 ≤ ∑ t, |x t ω| ^ (4*r:ℝ) :=
    sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hY0 (ω : Ω) : 0 ≤ Y ω := Real.rpow_nonneg (hs ω) _
  have hxY (ω : Ω) (t : τ) : x t ω ≤ Y ω := by
    have h1 := single_le_sum (f := fun t => |x t ω| ^ (4*r:ℝ))
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (mem_univ t)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 (one_div_nonneg.mpr hr0.le)
    rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hr0.ne', ← one_div] at h2
    exact (le_abs_self _).trans h2
  have hY : T.moment (4*r) Y ≤ N * a := by
    rw [T.moment_le_iff hr0 (by positivity)]
    have h1 (ω : Ω) : |Y ω| ^ (4*r:ℝ) = ∑ t, |x t ω| ^ (4*r:ℝ) := by
      rw [abs_of_nonneg (hY0 ω)]
      simp only [Y]
      rw [one_div, Real.rpow_inv_rpow (hs ω) hr0.ne']
    simp only [h1]
    rw [T.mean_sum]
    refine (sum_le_sum fun t _ => (T.moment_le_iff hr0 ha.le).mp (hxa t)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, Real.mul_rpow hN.le ha.le]
    congr 1
    simp only [N]
    rw [one_div, Real.rpow_inv_rpow hc.le hr0.ne']
  let η := √(b / (N * a))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have h1 : T.moment (4*r) (fun ω => quad fun t => x t ω) ≤ T.moment (4*r) fun ω =>
      η * Y ω + η⁻¹ * S ω := Schatten.Tree.moment_mono hr0.le fun ω => by
    have h2 := quad_le_two (fun t => hx t ω) (hxY ω) (hY0 ω) (hS ω) (h ω) hη
    have h3 : 0 ≤ η⁻¹ * S ω := mul_nonneg (inv_nonneg.mpr hη.le) (hS ω)
    rw [abs_of_nonneg (quad_nonneg _), abs_of_nonneg (add_nonneg (mul_nonneg hη.le (hY0 ω)) h3)]
    rwa [div_eq_inv_mul] at h2
  refine h1.trans ((T.moment_add_le hr' _ _).trans ?_)
  rw [T.moment_smul hr0, T.moment_smul hr0, abs_of_pos hη, abs_of_pos (inv_pos.mpr hη)]
  have h2 := mul_le_mul_of_nonneg_left hY hη.le
  have h3 := mul_le_mul_of_nonneg_left hSb (inv_nonneg.mpr hη.le)
  have h6 : b = η * η * (N * a) := by
    rw [show η * η = b / (N*a) from Real.mul_self_sqrt (by positivity)]
    field_simp
  have h4 : √(N * a * b) = η * (N * a) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    exact (congrArg (N * a * ·) h6).trans (by ring)
  have h5 : √(N * a * b) = η⁻¹ * b := by
    rw [h4, eq_inv_mul_iff_mul_eq₀ hη.ne', ← mul_assoc]
    exact h6.symm
  change _ ≤ 2 * √(N * a * b)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
