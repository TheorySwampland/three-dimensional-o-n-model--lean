module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Chart
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Rate

/-! A vanishing comparison cost per site for every projected window on
the finite torus. The spacing parameter is chosen first, uniformly
in the size of the face and the ambient torus, os/vector/patch.md,
lines 58–67 and os/vector/bridge.md, lines 21–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter
open scoped Topology

open MeasureTheory LeeYang Capacity PhaseDiagram LayerChain Strip

variable {K T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {a j : Fin N} {β : ℝ} {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ}
    {F G : (T → Spin N) → ℝ}

variable [Fintype K]

theorem projects (h : Chart p k L w t) (hβ : 0 ≤ β) (haj : a ≠ j) {ε : ℝ}
    (he : (Fintype.card K:ℝ) * price j β w ≤ ε) :
    Projects a j β p k L w t (ε * (face k L).card) := by
  intro F hf hh
  let G (b : K) := fun σ : T → Spin N => F b (project a j σ)
  have hG (b : K) : Continuous (G b) := (F b).continuous.comp (continuous_project a j)
  have hp (b : K) (σ) : 0 ≤ G b σ := hf b _
  have ho (b) : Observed a j (region p k L (t b) (w+1)) (G b) :=
    fun _ _ h => hh b _ _ h
  obtain ⟨hl,hu⟩ := compare_all h hβ haj hG hp ho Finset.univ
  let μ := (torusLaw N β p).toMeasure
  have hn : 0 ≤ ∏ b, ∫ σ, G b σ ∂μ := Finset.prod_nonneg fun b _ =>
    integral_nonneg (hp b)
  have hb : ((Finset.univ : Finset K).card : ℝ) * (price j β w * (face k L).card) ≤
      ε * (face k L).card := by
    rw [Finset.card_univ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hb)) hn).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) hn)⟩

theorem projectionRate (haj : a ≠ j) (hβ : 0 ≤ β) (k : Fin 3) : ProjectionRate a j β k := by
  intro ε hε
  have he : Tendsto (fun w => 3 * price j β w) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_price j β).const_mul 3
  filter_upwards [he.eventually_lt_const hε] with w hw
  filter_upwards with L
  intro K _ _ hk t
  filter_upwards with n
  intro h
  apply projects h hβ haj
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (Fintype.card K:ℝ) ≤ 3)
    (price_nonneg j hβ w)).trans hw.le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
