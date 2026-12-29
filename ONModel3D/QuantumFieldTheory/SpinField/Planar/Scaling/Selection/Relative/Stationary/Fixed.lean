module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Step

/-! Fix the genuine finite-letter table simultaneously on the
whole stationary set. The common analytic neighborhood is used
only for pointwise identities, with no uniform bound on entries
as the detection window grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module Terminal Residue Residue.Fixed
open Reference (Table Channel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology

variable {A ι X κ : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Table A} {P : Pattern A → MvPowerSeries ι ℝ}
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℝ}
    {m : ℕ} {K : Channel m A} {g : κ → (ι → ℝ) → ℝ}

def residual (K : Channel m A) (p : X → Table A) (x : Pattern A) (z : X) : ℝ :=
  K.advance (p z) x.1 x.2 - p z x.1 x.2

theorem Recognizes.residual (h : Recognizes b F P p) (ht : Carries K P F)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hi : Generates (fun i => complexSeries ι (F i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    Reference.Vanishes (fun z : X => fun i => g i (b.equivFunL z)) (residual K p) := by
  intro c hc h₀ hs x
  obtain ⟨v,hv⟩ := hc
  obtain ⟨a,ha,hr⟩ := exists_arc (chart_zero b hv h₀)
  have he := (hi.arc hg hv h₀ ha hr).mpr hs
  choose u hu hf using h c v hv h₀ a ha hr he
  have hh : Expands (fun t => K.advance (p (c t)) x.1 x.2) (u x) := by
    have h₁ := eventually_all.mpr fun w => hu ⟨K.support x.1,w⟩
    filter_upwards [h₁] with t hw
    have hm : HasSum (fun n => ∑ w, (t^n • u ⟨K.support x.1,w⟩ n) *
        (K.block x.1 w).mass x.2) (K.advance (p (c t)) x.1 x.2) := by
      rw [Channel.advance]
      exact hasSum_sum fun w _ => (hw w).mul_right _
    refine hm.congr_fun fun n => ?_
    rw [← transition ht hz ha he x n hf,Finset.smul_sum]
    simp only [smul_eq_mul,mul_assoc]
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hh.sub (hu x)] with t h'
  simpa [Stationary.residual,FormalMultilinearSeries.coeff] using h'

variable [FiniteDimensional ℝ X]

theorem Recognizes.fixed (h : Recognizes b F P p) (ht : Carries K P F)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hi : Generates (fun i => complexSeries ι (F i)) g) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hp : ∀ᶠ z in 𝓝 0, ∀ x : Pattern A, AnalyticAt ℝ (fun y => p y x.1 x.2) z) :
    ∀ᶠ z in 𝓝 0, (fun i => g i (b.equivFunL z)) = 0 → K.advance (p z) = p z := by
  have ha (i : κ) : AnalyticAt ℝ (fun z => g i (b.equivFunL z)) 0 :=
    (hg i).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  have h₀ : (fun i => g i (b.equivFunL 0)) = 0 := by
    rw [map_zero]
    exact funext (hi.zero fun i => by
      rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,hz,Complex.ofReal_zero])
  have hu : ∀ᶠ z in 𝓝 0, ∀ x, AnalyticAt ℝ (Stationary.residual K p x) z := by
    filter_upwards [hp] with z he
    intro x
    refine AnalyticAt.fun_sub ?_ (he x)
    exact Finset.analyticAt_fun_sum _ fun w _ =>
      (he ⟨K.support x.1,w⟩).fun_mul analyticAt_const
  filter_upwards [Prepare.identity ha h₀ (h.residual ht hz hi hg) hu] with z he hs
  exact funext fun s => funext fun w => sub_eq_zero.mp (he hs ⟨s,w⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
