module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Movement
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Penalty
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Definition
import Mathlib.Tactic

/-! A common bound for the initial and incremental observations. The
coefficient of the single price is independent of the number of replicas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory

theorem scalar {D C A t b h Y H heat M K ℓ σ L R m k W move jac entropy : ℝ} {n : ℕ}
    (hD : 0 ≤ D) (ht : 0 < t) (hh : 0 ≤ h) (hb : 0 < b) (hhb : h ≤ b)
    (hb1 : b ≤ 1) (htn : t * n ≤ Y)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 0 ≤ M) (hH : 0 ≤ H) (he : 0 ≤ heat)
    (hK : 1 ≤ K) (htail : Real.exp (-K) ≤ t) (hL : 0 ≤ L) (hLA : L ≤ A * (1 + K))
    (hR : 1 ≤ R) (hm : 0 ≤ m) (hmR : m ≤ 3 * R) (hσ : 0 < σ)
    (hℓ : t / 2 ≤ ℓ) (hℓ' : ℓ ≤ 1) (hk : k ≤ Y)
    (hS : entropy ≤ D * t ^ 2 * n + ℓ * Y) (hW : W ≤ M + t * n + entropy)
    (hX : move ≤ C * R * h ^ 2 * Y) (hX' : move ≤ C * R * σ ^ 2 * (Y + heat))
    (hZ : jac ≤ C * R * (Y + H)) :
    M + t * n + (1 + ℓ⁻¹) * (m * entropy) +
      Tangent.estimate D b K σ b L n k W move jac (2 * Real.exp (1 / 2) * m * n) ≤
    factor D C A * (M + R * (1 + K) ^ 2 * (Y + H + heat)) := by
  let U := M + R * (1 + K) ^ 2 * (Y + H + heat)
  have hY := (mul_nonneg ht.le (Nat.cast_nonneg _)).trans htn
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK1 : 1 + K ≤ (1 + K) ^ 2 := by nlinarith only [hK0, sq_nonneg K]
  have hK2 : 1 ≤ (1 + K) ^ 2 := (le_add_of_nonneg_right hK0).trans hK1
  have h1 : R * (1 + K) ^ 2 * (Y + H + heat) ≤ U := le_add_of_nonneg_left hM
  have h2 : R * (Y + H + heat) ≤ U :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR0 hK2) (by positivity)).trans h1
  have h3 : R * (1 + K) ^ 2 * Y ≤ U :=
    (mul_le_mul_of_nonneg_left (by linarith only [hH, he]) (by positivity)).trans h1
  have h4 : (1 + K) * Y ≤ U :=
    (mul_le_mul_of_nonneg_right
      (hK1.trans (le_mul_of_one_le_left (sq_nonneg _) hR)) hY).trans h3
  have h5 : Y ≤ U := (le_mul_of_one_le_left hY (le_add_of_nonneg_right hK0)).trans h4
  have h6 : R * Y ≤ U :=
    (mul_le_mul_of_nonneg_left (by linarith only [hH, he]) hR0).trans h2
  have h7 : M + t * n ≤ U := by
    apply add_le_add le_rfl
    refine htn.trans ?_
    exact (le_mul_of_one_le_left hY (hR.trans (le_mul_of_one_le_right hR0 hK2))).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hH, he]) (by positivity))
  have h8 : R * (Y + heat) ≤ U :=
    (mul_le_mul_of_nonneg_left (by linarith only [hH]) hR0).trans h2
  have h9 : R * (Y + H) ≤ U :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) hR0).trans h2
  obtain ⟨hbase, hw⟩ := entropy_le hD ht htn hℓ hℓ' hS hW hm hmR h7 h5 h6
  obtain ⟨hp, hk'⟩ := price_terms_le hb hb1 hA hL hLA ht htail htn hk hw h5 h4
  have hx := movement_le D hC hK0 hR0 hY hb hh hhb hσ hX hX' h3 h8
  have hn := noise_le hb hR0 hmR htail htn h6
  have hj : 2 * jac ≤ 2 * C * U := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hZ.trans ?_) (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h9 hC
  conv_rhs => rw [factor, add_mul]
  apply add_le_add hbase
  conv_rhs => rw [add_mul, add_mul, add_mul, add_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add hx hn) hj) hp) hk'

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ : E → ℝ} {d : V → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}
  {D C A t b h Y H heat M K ℓ σ L R m k W move jac entropy : ℝ}

theorem compress (p : Passage.Ready u v J s₀ d D t b h Y π)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 0 ≤ M) (hH : 0 ≤ H) (he : 0 ≤ heat)
    (hK : 1 ≤ K) (htail : Real.exp (-K) ≤ t) (hL : 0 ≤ L) (hLA : L ≤ A * (1 + K))
    (hR : 1 ≤ R) (hm : 0 ≤ m) (hmR : m ≤ 3 * R) (hσ : 0 < σ)
    (hℓ : t / 2 ≤ ℓ) (hℓ' : ℓ ≤ 1) (hk : k ≤ Y)
    (hS : entropy ≤ D * t ^ 2 * Fintype.card V + ℓ * Y) (hW : W ≤ M + t * Fintype.card V + entropy)
    (hX : move ≤ C * R * h ^ 2 * Y) (hX' : move ≤ C * R * σ ^ 2 * (Y + heat))
    (hZ : jac ≤ C * R * (Y + H)) :
    M + t * Fintype.card V + (1 + ℓ⁻¹) * (m * entropy) +
      Tangent.estimate D b K σ b L (Fintype.card V) k W move jac (2 * Real.exp (1 / 2) * m * Fintype.card V) ≤
    factor D C A * (M + R * (1 + K) ^ 2 * (Y + H + heat)) :=
  scalar p.net.nonneg p.pos p.cut.le (p.pos.trans_le p.lower) p.width p.upper p.floor
    hC hA hM hH he hK htail hL hLA hR hm hmR hσ hℓ hℓ' hk hS hW hX hX' hZ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
