module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Scale

/-! Project onto an intermediate plane. The real-plane Markov property and stationarity identify every translated test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Stiffness.Markov CenterPlane

theorem field_tame (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (x : Site) :
    Tame (field i j ν R x) := tame_continuous (Mirror.appell_continuous _)

theorem field_dep (h : a ≤ x 0) :
    DependsOn (field i j ν R x) (upper 0 a) := by
  intro σ τ he
  unfold field appellAt Tensor.appell Tensor.corrected
  refine sum_congr rfl fun _ _ => congrArg (· * _) (prod_congr rfl fun e _ => ?_)
  simp only [signalAt,amp,atSite,he x h]

theorem field_shift (hr : IsReflectionPositiveState ν.toMeasure) (z : Site) (σ : SpinConfiguration N) :
    field i j ν R (x+z) σ = field i j ν R x (Model.move z σ) := by
  have h (s : Finset (Fin 1)) :
      Tensor.cumulant (state ν.toMeasure) (fun a => signalAt i j ν R (atSite (x+z) a)) s =
        Tensor.cumulant (state ν.toMeasure) (fun a => signalAt i j ν R (atSite x a)) s := by
    refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun A _ => ?_)
    exact Ratio.Trace.Shift.integral_preserving (Ratio.Trace.Shift.stationary hr z)
      (continuous_finsetProd A fun a _ => Mirror.signal_continuous i j ν R (atSite x a))
  rw [field,field,appellAt,appellAt,Tensor.appell,Tensor.appell,funext h]
  rfl

theorem plane (h : Threshold.BoundaryState β ν) (i j : Fin N) (R : ℕ) (ha : a ≤ x 0) :
    ∃ F, Tame F ∧ Measurable[observed N (level 0 a)] F ∧
      condExp (past N a) ν.toMeasure (field i j ν R x) =ᵐ[ν.toMeasure] F := by
  have hf := field_tame i j ν R x
  obtain ⟨B,hB⟩ := hf.2
  have h₀ := (abs_nonneg _).trans (hB ν.toMeasure.nonempty_of_neZero.some)
  let G := given ν (level 0 a) (field i j ν R x)
  have hg : Measurable[observed N (level 0 a)] (clip B G) :=
    measurable_const.max (stronglyMeasurable_condExp.measurable.min measurable_const)
  have hb : ∀ᵐ σ ∂ν.toMeasure, |G σ| ≤ B :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall hB)
  refine ⟨_,⟨hg.mono (observed_le _ _) le_rfl,B,abs_clip_le_cut h₀ _⟩,hg,?_⟩
  refine (given_lower h.pos (Mirror.Small.phase h) 0 a hf.integrable
    (measurable_observed hf.1 (field_dep ha)).stronglyMeasurable).trans ?_
  filter_upwards [hb] with σ hσ
  obtain ⟨h₁,h₂⟩ := abs_le.mp hσ
  change G σ = _
  rw [clip,min_eq_left h₂,max_eq_right h₁]

theorem translate (hr : IsReflectionPositiveState ν.toMeasure) (z : Site)
    (he : condExp (past N a) ν.toMeasure (field i j ν R x) =ᵐ[ν.toMeasure] F) :
    condExp (past N (a+z 0)) ν.toMeasure (field i j ν R (x+z)) =ᵐ[ν.toMeasure]
      (fun σ => F (Model.move z σ)) := by
  have hp : MeasurePreserving (reindex (N := N) (Equiv.addRight z)) ν.toMeasure ν.toMeasure :=
    Ratio.Trace.Shift.stationary hr _
  have hh (y : Site) : (Equiv.addRight z) y ∈ lower 0 (a+z 0) ↔ y ∈ lower 0 a := by
    change y 0 + z 0 ≤ a+z 0 ↔ y 0 ≤ a
    omega
  have hm := condExp_reindex _ hp hh (field_tame i j ν R x).integrable
  refine (condExp_congr_ae (.of_forall (field_shift hr z))).trans ?_
  exact hm.trans (hp.quasiMeasurePreserving.ae_eq_comp he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
