module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BadRate
import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Decay

/-! Absorb the number of candidate families. This step precedes the
choice of a field-dependent cutoff on the number of visited boxes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open Real (exp log)
open PhaseDiagram.Scalar (badRate badRate_cancel spreadCount spreadCount_pos)

theorem rate {q : ℝ} (hq : q ∈ Set.Ioc (0:ℝ) 1) (D : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {k : ℕ}, 0 < k → ∀ {w ε : ℝ},
      w ≤ exp (-(k:ℝ)) → 0 ≤ ε →
      (1-q)^(k/4) + 2*w + (2 * (spreadCount:ℝ))^k *
        (2 * (2 * (exp (-badRate * k) + exp (D*k) * ε))) ≤
        C * exp (-c * k) + exp (C*k) * ε := by
  let c := q / (4 * (32 * (1:ℕ) : ℝ)^(1/4 : ℝ))
  let C := max 9 (4 + log (2 * (spreadCount:ℝ)) + D)
  have hc : 0 < c := by have := hq.1; unfold c; positivity
  have hC : 9 ≤ C := le_max_left ..
  refine ⟨c,C,hc,(by norm_num : (0:ℝ) < 9).trans_le hC,?_⟩
  intro k hk w ε hw he
  have hs : (1-q)^(k/4) + 6 * exp (-(k:ℝ)) ≤ 9 * exp (-c*k) := by
    have hl : k^4 < 32*1*k^4 := by have : 0 < k^4 := by positivity
                                   omega
    have ht := Stiffness.Frozen.stretched_le hq (by decide : 1 ≤ (1:ℕ)) hl
    rw [Nat.cast_pow, ← Real.rpow_natCast (k:ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((4:ℕ):ℝ) * (1/4:ℝ) = 1 by norm_num, Real.rpow_one, ← neg_mul] at ht
    exact ht
  have hu : 4 * (2 * (spreadCount:ℝ))^k * exp (D*k) ≤ exp (C*k) := by
    have hp : 0 < (spreadCount:ℝ) := Nat.cast_pos.mpr spreadCount_pos
    have ht : 4 ≤ exp (4 * (k:ℝ)) := (by
      have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
      linarith only [hk',Real.add_one_le_exp (4*(k:ℝ))])
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ (2 * (spreadCount:ℝ))^k)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_log (by positivity : 0 < 2 * (spreadCount:ℝ)),
      ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    exact (show 4*k + k * log (2 * (spreadCount:ℝ)) + D*k =
      (4 + log (2 * (spreadCount:ℝ)) + D) * k by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg k))
  calc
    _ ≤ (1-q)^(k/4) + 2 * exp (-(k:ℝ)) + (2 * (spreadCount:ℝ))^k *
        (2 * (2 * (exp (-badRate * k) + exp (D*k) * ε))) :=
      add_le_add_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw zero_le_two)) _
    _ = ((1-q)^(k/4) + 6 * exp (-(k:ℝ))) +
        (4 * (2 * (spreadCount:ℝ))^k * exp (D*k)) * ε := by
      rw [← badRate_cancel]
      ring
    _ ≤ _ := add_le_add (hs.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_right hu he)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
