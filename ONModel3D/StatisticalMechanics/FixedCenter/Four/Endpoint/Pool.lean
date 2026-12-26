module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Estimate
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Vector

/-! Integrate the envelope on every central coordinate conditional on
the original spins. Their compact state space suffices for the remaining
spin integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

theorem integrable_joint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X × Y → ℝ} {g : X → ℝ}
    (hm : Measurable f) (hf : ∀ z, 0 ≤ f z)
    (hi : ∀ x, Integrable (fun y => f (x,y)) ν) (hg : Integrable g μ)
    (hle : ∀ x, (∫ y, f (x,y) ∂ν) ≤ g x) : Integrable f (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hi, hg.mono' hm.aestronglyMeasurable.norm.integral_prod_right'
    (ae_of_all _ fun x => ?_)⟩
  simp only [Real.norm_of_nonneg (hf _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun y => hf (x,y))]
  exact hle x

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E)

def cover (p s : ℝ) (z : Base N V E) := ∏ i, envelope p s (z.2 i)

theorem continuous_cover (p s : ℝ) : Continuous (cover (N := N) (V := V) (E := E) p s) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_envelope p s).comp ((continuous_apply i).comp continuous_snd)

theorem cover_pos (p s : ℝ) (z : Base N V E) : 0 < cover p s z :=
  prod_pos fun _ _ => envelope_pos _ _ _

theorem central_cover (hb : cost p * s ≤ 1/(16*G.β)) (σ : V → Spin N) :
    Integrable (fun C => cover p s (G.start (σ,C)))
      (Measure.pi fun _ : Center E => Normal.gauss G.β 0) ∧
    (∫ C, cover p s (G.start (σ,C)) ∂Measure.pi fun _ : Center E => Normal.gauss G.β 0) ≤
      ∏ i, cap G.β p (G.μ σ i) := by
  have h (i : Center E) := envelope_integral G.pos hb (G.μ σ i)
  have hi : Integrable (fun C => ∏ i, envelope p s (C i))
      (Measure.pi fun i => Normal.gauss G.β (G.μ σ i)) :=
    Integrable.fintype_prod (fun i => (h i).1)
  have hp := G.center_preserving σ
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have hm : Measurable (fun C : Center E → ℂ => ∏ i, envelope p s (C i)) :=
    (continuous_finsetProd _ fun i _ => (continuous_envelope p s).comp (continuous_apply i)).measurable
  have he := integral_map (μ := Measure.pi fun _ : Center E => Normal.gauss G.β 0)
    hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq, integral_fintype_prod_eq_prod (fun _ : Center E => envelope p s)] at he
  exact he.symm.trans_le (prod_le_prod₀
    (fun i _ => integral_nonneg fun C => (envelope_pos p s C).le) (fun i _ => (h i).2))

variable [Fintype V]

theorem pool_cover (hb : cost p * s ≤ 1/(16*G.β)) :
    Integrable (cover p s) G.pool := by
  have := Moderate.Record.law_probability G.continuous_H
  have hm := (continuous_cover (N := N) (V := V) (E := E) p s).measurable
  rw [Graph.pool, integrable_map_measure hm.aestronglyMeasurable G.continuous_start.measurable.aemeasurable]
  have hc : Continuous (fun σ => ∏ i, cap G.β p (G.μ σ i)) :=
    continuous_finsetProd _ fun i _ =>
      (continuous_cap G.β p).comp ((continuous_apply i).comp G.continuous_μ)
  exact integrable_joint (hm.comp G.continuous_start.measurable)
    (fun _ => (cover_pos _ _ _).le) (fun σ => (central_cover G hb σ).1)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun σ => (central_cover G hb σ).2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
