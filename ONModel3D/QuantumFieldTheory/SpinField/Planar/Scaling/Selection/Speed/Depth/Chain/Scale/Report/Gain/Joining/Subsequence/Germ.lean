module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Defect

/-! Any two finite analytic lists detecting the same formal arcs
cut out the same real germ. This lets one use a fixed list for
the stationary experiment, including at a singular zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module Terminal Residue Residue.Fixed
open scoped Topology

variable {ι κ τ X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : ι → MvPowerSeries ι ℂ} {g : κ → (ι → ℝ) → ℝ} {p : τ → (ι → ℝ) → ℝ}

theorem Generates.local_zero (h : Generates F g) (b : Basis ι ℝ X)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hg : ∀ j, AnalyticAt ℝ (g j) 0)
    (k : Generates F p) (hp : ∀ j, AnalyticAt ℝ (p j) 0) :
    ∀ᶠ x in 𝓝 (0:X), (fun i => g i (b.equivFunL x)) = 0 →
      (fun j => p j (b.equivFunL x)) = 0 := by
  let v (x : X) (i : κ) := g i (b.equivFunL x)
  let u (j : τ) (x : X) := p j (b.equivFunL x)
  have hv (i : κ) : AnalyticAt ℝ (fun x => v x i) 0 :=
    (hg i).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  have hu (j : τ) : AnalyticAt ℝ (u j) 0 :=
    (hp j).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  have h₀ : v 0 = 0 := by
    funext i
    simpa only [v,map_zero,Pi.zero_apply] using h.zero hz i
  have hd : Reference.Vanishes v u := by
    intro c hc hc₀ he j
    obtain ⟨s,hs⟩ := hc
    obtain ⟨a,ha,hr⟩ := exists_arc (chart_zero b hs hc₀)
    have ha₀ := (h.arc hg hs hc₀ ha hr).mpr he
    have hh := (k.arc hp hs hc₀ ha hr).mp ha₀
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hh] with t ht
    have ht' : u j (c t) = 0 := congrFun ht j
    change HasSum (fun n : ℕ => t ^ n • (0:ℝ)) (u j (c (0+t)))
    rw [zero_add,ht']
    simpa only [smul_zero] using (hasSum_zero (α := ℝ) (β := ℕ))
  have hu' := eventually_all.mpr fun j => (hu j).eventually_analyticAt
  filter_upwards [Prepare.identity hv h₀ hd hu'] with x hx
  exact fun he => funext (hx he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
