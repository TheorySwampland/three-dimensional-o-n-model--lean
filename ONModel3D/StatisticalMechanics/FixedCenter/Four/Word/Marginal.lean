module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Moment

/-! The original spin marginal and the corresponding pressure assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}
open Five.Change (Moment)
open Moderate.Record (law_probability mean_eq_integral)
open QuantumFieldTheory.SpinField.Critical.Charge (continuous_coord)

variable [Fintype V] [Fintype E] (G : Graph N V E)

theorem spin_preserving (s : ℝ) :
    MeasurePreserving (fun x : Snapshot N V E => x.1.1) (G.snap s)
      (Moderate.Record.law G.H) := by
  have h : MeasurePreserving (fun x : Snapshot N V E => x.1.1) (Outside.free G s)
      (Moderate.Record.law G.H) :=
    measurePreserving_fst.comp measurePreserving_fst
  have he := Outside.draw_preserving G s
  refine ⟨h.measurable, ?_⟩
  rw [← he.map_eq, Measure.map_map h.measurable he.measurable]
  exact h.map_eq

omit [Fintype V] [Fintype E] in
theorem continuous_endpoint (k : ℕ) :
    Continuous (Harmonic.endpoint G.a G.b G.c G.d k) :=
  Complex.continuous_re.comp (((continuous_coord G.a G.b).pow k).mul
    (Complex.continuous_conj.comp ((continuous_coord G.c G.d).pow k)))

theorem spin_moment (s : ℝ) {F : (V → Spin N) → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : Real.log (LeeYang.mean G.H (fun σ => Real.exp (F σ))) ≤ B) :
    Moment (G.snap s) (fun x => F x.1.1) B := by
  have := law_probability G.continuous_H
  have h := spin_preserving G s
  have hi : Integrable (fun σ => Real.exp (F σ)) (Moderate.Record.law G.H) :=
    hF.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx : Integrable (fun x => Real.exp (F x.1.1)) (G.snap s) :=
    h.integrable_comp_of_integrable hi
  rw [mean_eq_integral, ← h.map_eq, integral_map h.measurable.aemeasurable
    hF.rexp.aestronglyMeasurable] at hB
  exact (Moment.log hx).mono hB

theorem endpoint_moment (s t : ℝ) {B : ℝ} (hB : Real.log (LeeYang.mean G.H
    (fun σ => Real.exp (t * ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (σ i)))) ≤ B) :
    Moment (G.snap s) (fun x => t * ∑ i, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i)) B :=
  spin_moment G s (continuous_const.mul
    (continuous_finsetSum _ fun i _ => (continuous_endpoint G k).comp (continuous_apply i))) hB

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
