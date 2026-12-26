module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Test

/-! A weighted first-moment bound with freely chosen coefficient of the
shifted pressure, centerstep/transfer.md (5). The cost of the test is
proportional to the original squared radius even near zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset
open Moderate.Exchange (tableGain tableGain_nonneg tableLog_lipschitz)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D M : ℝ} {w l : V → ℝ}

/-- A cost per weighted site in the ordinary graph. -/
def price (D M : ℝ) : ℝ := D ^ 2 * Real.exp M / 2 * Real.exp M

theorem price_nonneg (D M : ℝ) : 0 ≤ price D M := by unfold price; positivity

private theorem scale_increment {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hM : 0 ≤ M) :
    a * Real.exp (M*b) ≤ Real.exp M ∧
      |a * Real.exp (M*b) - a| ≤ Real.exp M * (b * a) := by
  have h1 := mul_le_of_le_one_right hM hb.2
  have he := Real.exp_le_exp.mpr h1
  have hp := Real.one_le_exp (mul_nonneg hM hb.1)
  refine ⟨(mul_le_of_le_one_left (Real.exp_pos _).le ha.2).trans he, ?_⟩
  have hc := convexOn_exp.2 (Set.mem_univ M) (Set.mem_univ 0) hb.1
    (sub_nonneg.mpr hb.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  rw [abs_of_nonneg (sub_nonneg.mpr (le_mul_of_one_le_right ha.1 hp)), mul_comm M b]
  have h : Real.exp (b * M) ≤ b * Real.exp M + 1 := by linarith only [hc, hb.1]
  linarith only [mul_le_mul_of_nonneg_left h ha.1]

/-- Increasing each original squared radius by a factor exp(M lᵢ) costs
at most a constant times the weighted sum of the original radii. -/
theorem ordinary_cost (h : Network u v J D) (hw : w ∈ Set.Icc 0 1)
    (hM : 0 ≤ M) (hl : l ∈ Set.Icc 0 1) :
    Z u v J 0 (rescale w (fun i => M * l i)) ≤
      Real.exp (price D M * ∑ i, l i * w i) * Z u v J 0 w := by
  let y := rescale w (fun i => M * l i)
  have hs (i : V) : y i ≤ Real.exp M ∧ |y i - w i| ≤ Real.exp M * (l i * w i) :=
    scale_increment ⟨hw.1 i, hw.2 i⟩ ⟨hl.1 i, hl.2 i⟩ hM
  have hx (i : V) : 0 ≤ w i ∧ w i ≤ Real.exp M :=
    ⟨hw.1 i, (hw.2 i).trans (Real.one_le_exp hM)⟩
  have hy (i : V) : 0 ≤ y i ∧ y i ≤ Real.exp M :=
    ⟨rescale_nonneg hw.1 _ i, (hs i).1⟩
  have ht := tableLog_lipschitz h.off h.strength (Real.exp_pos M).le h.degree hx hy
  have hcost : F u v J 0 y - F u v J 0 w ≤ price D M * ∑ i, l i * w i := by
    rw [F_zero, F_zero, price, mul_assoc (_ / _), mul_sum (a := Real.exp M)]
    exact ((le_abs_self _).trans ht).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => (hs i).2) (by positivity))
  rw [← Real.log_le_log_iff (Z_pos h _ _) (mul_pos (Real.exp_pos _) (Z_pos h _ _)),
    Real.log_mul (Real.exp_pos _).ne' (Z_pos h _ _).ne', Real.log_exp]
  exact sub_le_iff_le_add.mp hcost

theorem visits_cost (h : Network u v J D) (t : E → ℝ) (hw : w ∈ Set.Icc 0 1)
    (hM : 0 < M) (hl : l ∈ Set.Icc 0 1) :
    2 * (M * ∑ i, l i * visits u v J t w i) ≤
      tableGain u v J (fun e => 2 * t e) w + price D (2 * M) * ∑ i, l i * w i := by
  let r (i) := M * l i
  let r' (i) := 2 * M * l i
  have ha : ∑ i, visits u v J t w i * r i = M * ∑ i, l i * visits u v J t w i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold r; ring
  have hf := hasSum_load h t w r
  rw [ha] at hf
  refine test h t hw.1 hf (fun m => ?_) (hasSum_term u v J 0 (rescale_nonneg hw.1 r'))
    (ordinary_cost h hw (by positivity : 0 ≤ 2 * M) hl)
  have he : 2 * load u v r m = load u v r' m := by
    rw [load, load, mul_sum]
    exact sum_congr rfl fun i _ => by unfold r r'; ring
  rw [he, term_rescale]

theorem visits_bound (D : ℝ) {M : ℝ} (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ},
      Network u v J D → ∀ (t : E → ℝ) {w : V → ℝ}, w ∈ Set.Icc 0 1 →
        ∀ l : V → ℝ, l ∈ Set.Icc 0 1 →
          ∑ i, l i * visits u v J t w i ≤
            M⁻¹ * tableGain u v J (fun e => 2 * t e) w + C * ∑ i, l i * w i := by
  have hp := price_nonneg D (2 * M)
  refine ⟨M⁻¹ * (price D (2*M) + 1), by positivity, ?_⟩
  intro V E _ _ _ u v J h t w hw l hl
  have hv := visits_cost h t hw hM hl
  have hn : 0 ≤ M * ∑ i, l i * visits u v J t w i :=
    mul_nonneg hM.le (sum_nonneg fun i _ => mul_nonneg (hl.1 i) (visits_nonneg h t hw.1 i))
  have hx : 0 ≤ ∑ i, l i * w i := sum_nonneg fun i _ => mul_nonneg (hl.1 i) (hw.1 i)
  rw [mul_assoc M⁻¹, ← mul_add, ← mul_le_mul_iff_right₀ hM, mul_inv_cancel_left₀ hM.ne']
  linarith only [hv, hn, hx]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
