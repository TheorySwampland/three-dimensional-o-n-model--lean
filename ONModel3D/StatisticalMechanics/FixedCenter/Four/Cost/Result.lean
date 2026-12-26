module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Charge
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Total
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Small
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Dyadic

/-! Variance in the pressure window. Only a single loss in the small
power and a negligible error per site remain after sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Filter Moderate PhaseDiagram MeasureTheory Finset
open scoped Classical
open scoped Topology
variable {N : ℕ+} {a b c d : Fin N} {k : ℕ} {β h s u t L C : ℝ}

theorem bound (hab : a ≠ b) (hβ : 0 < β) (hca : c ≠ a) (hcb : c ≠ b) (hC : 0 < C) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ {k : ℕ} {s h : ℝ}, Pressure.Window β a b k u s h →
    ∀ {p t : ℝ}, 0 < p → p ≤ 1/2 → h = p*t → t ≤ 1 →
    Input hab (dyadicAction β a b k s h) c d h t C →
    let M := level β a b k s h
    let n : ℝ := Fintype.card (DyadicTorus k)
    let H := dyadicAction β a b k s h
    let L := Upper.slack u
    h*M*spread β a b c k s h*n ≤ L * (Variance.chance p H
      (fun ω σ => Upper.expense h t M (data hab H t L ω σ)) + u^10*n) := by
  filter_upwards [Sign.eventually_small,
    (show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ 1 / 2 from
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds),
    slack_large 8, slack_large (4*C*coefficient)] with u hu hu₁ hL hW k s h w p t hp hp₁ he ht₁ e
  have g := dyadic_model hab hβ w
  have ht := pos_of_mul_pos_right (w.hpos.trans_eq he) hp.le
  have hM : level β a b k s h ≤ 1 := by linarith only [w.high, hu₁]
  have hn : 0 < (Fintype.card (DyadicTorus k) : ℝ) := by positivity
  have hB := invoice g e hca hcb hp hp₁ w.hpos he hL
  have htotal := total g e hB hp hp₁ w.hpos he hL coefficient_pos hC w.mpos.le
  have ht' := small_tail hu w.small ht₁ w.mpos.le hM hn.le
  dsimp only
  rw [spread, mul_assoc (h * level β a b k s h), div_mul_cancel₀ _ hn.ne']
  exact htotal.trans (mul_le_mul hW (add_le_add le_rfl ht')
    (add_nonneg (g.expense_nonneg hp hp₁ ht hL w.mpos.le w.hpos)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg ht.le zero_le_one) w.mpos.le)
        (Real.exp_pos _).le) hn.le))
    (by linarith only [hL]))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
