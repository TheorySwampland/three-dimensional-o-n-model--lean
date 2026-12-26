module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Price
import Mathlib.Algebra.Order.Star.Real

/-! One set of rank bands for all low insertions. See positive/insert.md (5), (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Ranks)

variable {V : Type} {Λ : Scale V} {J ℓ b : ℕ}

/-- Cutoff for the small ranks. -/
def rankBase (Λ : Scale V) : ℕ := 16 * Λ.L

/-- The common cost for an insertion of at most six slots. -/
def price (Λ : Scale V) : ℝ := (Λ.v^6)⁻¹ * (rankBase Λ : ℝ)^3

theorem rankBase_pos (Λ : Scale V) : 0 < rankBase Λ := Nat.mul_pos (by decide) Λ.one_le

theorem price_pos (Λ : Scale V) : 0 < price Λ := by
  have := Λ.v_pos
  have := rankBase_pos Λ
  unfold price
  positivity

/-- The order of the table, the rank windows, and the bound on the coefficient. -/
structure RankPlan (Λ : Scale V) (J ℓ : ℕ) : Prop where
  height : 0 < Λ.T
  small : Λ.v ≤ 1
  last : J + 7 ≤ rankBase Λ * 2^ℓ
  scale : ∀ i < ℓ, ((rankBase Λ * 2^i : ℕ):ℝ)^(Λ.A/2) ≤ Λ.T+1

theorem exists_rankPlan (hT : 0 < Λ.T) (hv : Λ.v ≤ 1)
    (hJ : ((J:ℝ) + 7)^(Λ.A/2) ≤ Λ.T+1) : ∃ ℓ, RankPlan Λ J ℓ := by
  have h₁ : ∃ i : ℕ, J + 7 ≤ rankBase Λ * 2^i :=
    ⟨J+7,(Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ (rankBase_pos Λ))⟩
  refine ⟨Nat.find h₁,hT,hv,Nat.find_spec h₁,fun i hi => ?_⟩
  have h₂ := (lt_of_not_ge (Nat.find_min h₁ hi)).le
  have h₃ : ((rankBase Λ * 2^i : ℕ):ℝ) ≤ J + 7 := by exact_mod_cast h₂
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h₃ (div_nonneg Λ.A_nonneg (by norm_num))).trans hJ

theorem RankPlan.toRanks (h : RankPlan Λ J ℓ) (hb : b ≤ 6) :
    Ranks Λ b (J+1) (rankBase Λ) ℓ := by
  have := Λ.one_le
  refine ⟨h.height,?_,?_,le_trans ?_ h.last⟩
  · unfold rankBase; omega
  · unfold rankBase; omega
  · omega

theorem RankPlan.fine (h : RankPlan Λ J ℓ) (K : ℕ) : RankPlan (Lift.fine K Λ) J ℓ :=
  ⟨h.height,h.small,h.last,h.scale⟩

theorem RankPlan.price_le (h : RankPlan Λ J ℓ) (hb : b ≤ 6) :
    (Λ.v^b)⁻¹ * √((rankBase Λ : ℝ)^b) ≤ price Λ := by
  have h₁ := Λ.v_pos
  have h₂ : 1 ≤ (rankBase Λ : ℝ) := by exact_mod_cast rankBase_pos Λ
  have h₃ : Λ.v^6 ≤ Λ.v^b := pow_le_pow_of_le_one h₁.le h.small hb
  have h₄ := Real.sqrt_le_sqrt (pow_le_pow_right₀ h₂ hb)
  rw [show 6 = 3 * 2 from rfl, pow_mul, Real.sqrt_sq (by positivity)] at h₄
  exact mul_le_mul (inv_anti₀ (by positivity) h₃) h₄ (Real.sqrt_nonneg _) (by positivity)

theorem RankPlan.one_le_price (h : RankPlan Λ J ℓ) : 1 ≤ price Λ := by
  simpa using h.price_le (Nat.zero_le 6)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
