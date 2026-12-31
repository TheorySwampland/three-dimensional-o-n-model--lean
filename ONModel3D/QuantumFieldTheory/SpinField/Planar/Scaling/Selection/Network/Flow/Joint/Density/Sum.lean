module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series

/-! Integrate a weighted symbol with geometric factor one half.
The coefficient extraction is performed on the bounded table;
hence it commutes with this integral for every scalar test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Filter Module MeasureTheory
open scoped Topology

variable {κ ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {u : Wide} {x : (ι → ℝ) → Table.Map F.Tone}
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

private theorem half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : (ι → ℝ) → E} (ht : AnalyticAt ℝ T 0)
    (L : ℕ → E →L[ℝ] ℝ) (c : ℝ) (hc : ∀ n, ‖L n‖ ≤ c)
    (μ : Dual ℝ (Separated.Quotient Z M)) :
    HasSum (fun n => μ (sample Z M (fun z => (1/2:ℝ)^n * L n (T z))))
      (μ (sample Z M (fun z => ∫ n : ℕ, (1/2:ℝ)^n * L n (T z) ∂Measure.count))) := by
  have hs : Summable (fun n => (1/2:ℝ)^n • L n) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right c)
      fun n => ?_
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _)]
    exact mul_le_mul_of_nonneg_left (hc n) (pow_nonneg (by norm_num) _)
  obtain ⟨S,hS⟩ := hs
  have hi (y : E) : HasSum (fun n => (1/2:ℝ)^n * L n y) (S y) :=
    (ContinuousLinearMap.apply ℝ ℝ y).hasSum hS
  obtain ⟨y,hy⟩ := sample_linear Z M ht μ
  have he (n) : μ (sample Z M (fun z => (1/2:ℝ)^n * L n (T z))) = (1/2:ℝ)^n * L n y :=
    hy ((1/2:ℝ)^n • L n)
  simp only [he,fun z => count_series (hi (T z))]
  exact (hy S).symm ▸ hi y

set_option maxHeartbeats 800000 in
theorem terms (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (S : F.Quantity o (P × ℕ)) {c : Weight P} (hc : S.weight = c.pull Prod.fst measurable_fst)
    (p : P) (μ : Dual ℝ (Separated.Quotient Z M)) :
    HasSum (fun n => μ (sample Z M (fun z => (1/2:ℝ)^n * scalar o u x S (p,n) z)))
      (μ (sample Z M (fun z => ∫ n : ℕ, (1/2:ℝ)^n * scalar o u x S (p,n) z ∂Measure.count))) := by
  let L (n : ℕ) := (c.level u p) • (Table.eval (u,(p,n)))
  have hl (n) : ‖L n‖ ≤ ‖c.level u p‖ := by
    unfold L
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Table.eval_contract _)
  have ht := (sheet_analytic o u hx).continuousAt.tendsto
  rw [sheet_base o u h₀] at ht
  have he : ∀ᶠ z in 𝓝 0, ∀ n, scalar o u x S (p,n) z = L n (S.map (sheet o u x z)) := by
    filter_upwards [ht.eventually S.eval] with z hz n
    have h := hz u (p,n)
    rw [hc] at h
    exact h.symm.trans (mul_comm _ _)
  have ha := S.analytic.comp_of_eq (sheet_analytic o u hx) (sheet_base o u h₀)
  have hi := half Z M ha L _ hl μ
  have hb := Slot.Grid.congr Z M (f := fun z =>
      ∫ n : ℕ, (1/2:ℝ)^n * scalar o u x S (p,n) z ∂Measure.count)
    (g := fun z => ∫ n : ℕ, (1/2:ℝ)^n * L n (S.map (sheet o u x z)) ∂Measure.count)
    (he.mono fun z hz => by simp only [hz])
  rw [hb]
  refine hi.congr_fun fun n => congrArg μ (Slot.Grid.congr Z M ?_)
  exact he.mono fun z hz => congrArg (_ * ·) (hz n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
