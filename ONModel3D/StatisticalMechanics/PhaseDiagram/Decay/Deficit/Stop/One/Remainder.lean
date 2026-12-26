module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Total

/-! The contribution of terms retaining a raw gain after the Taylor expansion. Their total
variation vanishes as the number of reports increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {u : ℝ}

theorem norm_scalar (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (k : Fin K) (F : Entry V → Unit → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : Entry V, a.1 ≤ J → |F a ()| ≤ C) :
    norm 4 (Lift.cellRows site m J Λ I k F) ≤
      √(totalSquare J Λ.A Λ.L Λ.T Λ.height Λ.v) * C := by
  have ht := totalSquare_nonneg (J := J) (A := Λ.A) (L := Λ.L)
    (T := Λ.T) (H := Λ.height) Λ.v_pos
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [unit_sq,mul_pow,Real.sq_sqrt ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (labelWeight_sq_le site m Λ.v_pos I) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  simp only [Lift.cellRows,of_apply]
  split_ifs
  · rw [mul_pow,← sq_abs (F _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (h _ (Nat.le_of_lt_succ a.1.isLt)) _) (sq_nonneg _)
  · rw [zero_pow two_ne_zero]
    positivity

theorem mixed_price (J : ℕ) : ∃ D, 0 ≤ D ∧
    ∀ {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m : ℕ}
      {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
      (B : Column S V) (Λ : Scale V) (I : Option (Set V)) {g : ℝ},
      (∀ x ω, |B.Q x ω| ≤ 1) → (∀ k ξ ω, |T.raw k ξ ω| ≤ g) → 0 ≤ g → g ≤ 1 →
      Charge B.site m J Λ I S.time B.mixed (fun ξ =>
        √(totalSquare J Λ.A Λ.L Λ.T Λ.height Λ.v) *
          (D * g * (2 * (K * g^2 + ∑ k, S.shiftSize B.v k ξ ^ 2)))) := by
  obtain ⟨D,hD,h⟩ := Walk.mixedTrail_uniform (le_refl (1:ℝ)) J
  refine ⟨D,hD,?_⟩
  intro V Ω _ μ K m T S _ _ B Λ I g hQ hg hg₀ hg₁
  refine Charge.of_total fun ξ => ?_
  let u := fun k => S.shiftSize B.v k ξ
  let a := √(totalSquare J Λ.A Λ.L Λ.T Λ.height Λ.v)
  have h₁ (k : Fin K) (hk : k ∈ univ.filter fun k : Fin K => k.val < S.time ξ) :
      norm 4 (Lift.cellRows B.site m J Λ I k (B.mixed ξ k)) ≤
        a * (D*g * (g+u k)^2) := by
    have hk' := (mem_filter.mp hk).2
    refine norm_scalar _ _ _ _ _ _ _ (by positivity) fun x hx => ?_
    unfold u
    rw [Low.Stop.shiftSize,Low.upTo_of_lt hk',mul_assoc D]
    exact h T k ξ (B.hv k ξ) (B.signal k ξ) (hg k ξ) hg₀ hg₁ B.hF B.bounded B.hQ hQ
      (S.mass_ne hk'.le) (S.mass_ne hk') (S.small ξ k hk') x hx
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum,← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.sqrt_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  have h₂ (k : Fin K) : (g+u k)^2 ≤ 2*(g^2 + u k^2) := by nlinarith [sq_nonneg (g-u k)]
  exact (sum_le_sum fun k _ => h₂ k).trans_eq (by
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
