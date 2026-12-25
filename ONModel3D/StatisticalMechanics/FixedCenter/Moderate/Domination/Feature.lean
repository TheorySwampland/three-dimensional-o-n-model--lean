module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Descent
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Torus
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement

/-! A family of features dominates the differences of a one-site reading across the edges
of the torus, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {k : ℕ} {β : ℝ}

/-- The weight of one edge without a table. -/
def link (β : ℝ) (x y : Spin N) : ℝ := Real.exp (β * ⟪x.val, y.val⟫_ℝ)

theorem link_pos (β : ℝ) (x y : Spin N) : 0 < link β x y := Real.exp_pos _

theorem continuous_link (β : ℝ) : Continuous fun z : Spin N × Spin N => link β z.1 z.2 :=
  (continuous_const.mul ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd))).rexp

theorem exp_action (σ : DyadicTorus k → Spin N) :
    Real.exp (Large.action β (dyadicProjection k) σ) =
      ∏ e, link β (σ (ends k (e, false))) (σ (ends k (e, true))) := by
  rw [← Large.Response.exchange_eq, LayerBridge.Capacity.exchange, Real.exp_sum]
  rfl

theorem exp_table (g : DyadicTorus k × Fin 3 → ℝ) (F : Spin N → ℝ) (σ : DyadicTorus k → Spin N) :
    Real.exp (∑ e, g e * (F (σ e.1) - F (σ (Large.target (dyadicProjection k) e)))) *
        Real.exp (Large.action β (dyadicProjection k) σ) =
      ∏ e, Real.exp (g e * (F (σ (ends k (e, false))) - F (σ (ends k (e, true))))) *
        link β (σ (ends k (e, false))) (σ (ends k (e, true))) := by
  rw [exp_action, Real.exp_sum, Finset.prod_mul_distrib]
  rfl

variable {L Ω : Type} [MeasurableSpace Ω] {γ : Measure Ω}

/-- Finitely many square-integrable bounds have a common one. -/
theorem exists_envelope [IsProbabilityMeasure γ] {B : Type} [Finite B]
    {φ : L → Spin N → Ω → ℝ} (hm : ∀ p, Measurable (Function.uncurry (φ p)))
    (hD : ∀ p, ∃ D : Ω → ℝ, Measurable D ∧ MemLp D 2 γ ∧ ∀ x ω, |φ p x ω| ≤ D ω) (t : B → L) :
    ∃ D, Enveloped γ (fun b => φ (t b)) D := by
  classical
  have := Fintype.ofFinite B
  choose D hD1 hD2 hD3 using hD
  have hn (p : L) (ω : Ω) : 0 ≤ D p ω := by
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
    exact (abs_nonneg _).trans (hD3 p s ω)
  have h2 : MemLp (fun ω => 1 + ∑ b, D (t b) ω) 2 γ :=
    (memLp_const 1).add (memLp_finsetSum _ fun b _ => hD2 (t b))
  refine ⟨fun ω => 1 + ∑ b, D (t b) ω, fun b => hm (t b),
    measurable_const.add (Finset.measurable_sum _ fun b _ => hD1 (t b)), fun ω => ?_,
    h2.integrable_mul h2, fun b x ω => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hn _ ω)
  · refine (hD3 (t b) x ω).trans ((Finset.single_le_sum (f := fun b => D (t b) ω)
      (fun b _ => hn _ ω) (Finset.mem_univ b)).trans ?_)
    exact le_add_of_nonneg_left zero_le_one

/-- The criterion for a domination. The pairing of a feature with itself is at most the
weight of an edge, and the weight of an edge with an entry of the table is at most the
pairing of two features, up to a Gaussian factor. -/
theorem dominated_of_feature [IsProbabilityMeasure γ] {F : Spin N → ℝ} {C : ℝ}
    {φ : L → Spin N → Ω → ℝ} (hm : ∀ p, Measurable (Function.uncurry (φ p)))
    (hD : ∀ p, ∃ D : Ω → ℝ, Measurable D ∧ MemLp D 2 γ ∧ ∀ x ω, |φ p x ω| ≤ D ω)
    (h0 : ∀ p x y, 0 ≤ kernel γ φ p p x y) (hK : ∀ p x y, kernel γ φ p p x y ≤ link β x y)
    (hb : ∀ b : ℝ, ∃ p q, ∀ x y, Real.exp (b * (F x - F y)) * link β x y ≤
      Real.exp (C * b ^ 2) * kernel γ φ p q x y) : Dominated β F C := by
  intro k w hw g
  choose p q hpq using hb
  let t (d : (DyadicTorus k × Fin 3) × Bool) : L := if d.2 then q (g d.1) else p (g d.1)
  obtain ⟨D, hφ⟩ := exists_envelope hm hD t
  have hwW (s : Spin N) : |w s| ≤ max 1 ‖w‖ := (w.norm_coe_le_norm s).trans (le_max_right _ _)
  have hc : Continuous fun σ : DyadicTorus k → Spin N =>
      (∏ e, link β (σ (ends k (e, false))) (σ (ends k (e, true)))) * ∏ v, w (σ v) :=
    (continuous_finsetProd _ fun e _ => (continuous_link β).comp
      (f := fun σ : DyadicTorus k → Spin N => (σ (ends k (e, false)), σ (ends k (e, true))))
      ((continuous_apply _).prodMk (continuous_apply _))).mul
      (continuous_finsetProd _ fun v _ => w.continuous.comp (continuous_apply v))
  have hi := hc.integrable_of_hasCompactSupport
    (μ := Measure.pi fun _ : DyadicTorus k => sphereLaw N) (.of_compactSpace _)
  have hle := total_le hφ (sphereLaw N) w.continuous.measurable (le_max_left 1 ‖w‖) hwW
    exists_mirror (fun s => (hw s).le) (K := link β) (fun b => h0 (t b)) (fun b => hK (t b)) hi id
  simp only [exp_action]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)
  rw [total, ← integral_const_mul]
  have hib : Integrable (fun σ : DyadicTorus k → Spin N =>
      (∏ e, bond γ (fun b => φ (t b)) (ends k) id σ e) * ∏ v, w (σ v))
      (Measure.pi fun _ => sphereLaw N) := by
    refine Integrable.of_bound ((Finset.measurable_prod _ fun e _ =>
      hφ.measurable_bond id e).mul (Finset.measurable_prod _ fun v _ =>
        w.continuous.measurable.comp (measurable_pi_apply v))).aestronglyMeasurable
      (cap (DyadicTorus k × Fin 3) (DyadicTorus k) γ D (max 1 ‖w‖)) (.of_forall fun σ => ?_)
    have hn := mass_nonneg γ D
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod, cap]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ =>
      (hφ.abs_kernel_le _ _ _ _).trans (by linarith))
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hwW _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by linarith)
  refine integral_mono_of_nonneg (.of_forall fun σ => ?_) (hib.const_mul _)
    (.of_forall fun σ => ?_)
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (Finset.prod_nonneg fun e _ => (link_pos β _ _).le)
      (Finset.prod_nonneg fun v _ => (hw _).le))
  · dsimp only
    rw [← exp_action, ← mul_assoc, exp_table, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun v _ => (hw _).le)
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun e _ => mul_nonneg (Real.exp_pos _).le (link_pos β _ _).le) fun e _ => hpq _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
