module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Trim

/-! Identify the formal and normed-space descriptions of a force.
Finite Taylor polynomials suffice to identify the formal coefficients.
The full force need not be convergent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Module PowerSeries UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc Restriction
open Selection.Path.Series (trim trim_eq trim_series)

variable {ι : Type} [Fintype ι] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (b : Basis ι ℝ X) {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι} {c : ℝ → X}
  {p : FormalMultilinearSeries ℝ X X} {F : ι → MvPowerSeries ι ℂ}

def chart (v : FormalMultilinearSeries ℝ ℝ X) : FormalMultilinearSeries ℝ ℝ (ι → ℝ) :=
  b.equivFunL.toContinuousLinearMap.compFormalMultilinearSeries v

theorem chart_series (h : HasFPowerSeriesAt c v 0) :
    HasFPowerSeriesAt (b.equivFunL ∘ c) (chart b v) 0 := by
  obtain ⟨r, hr⟩ := h
  exact (b.equivFunL.toContinuousLinearMap.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt

theorem chart_zero (h : HasFPowerSeriesAt c v 0) (h₀ : c 0 = 0) : chart b v 0 = 0 := by
  ext
  rw [(chart_series b h).coeff_zero, Function.comp_apply, h₀, map_zero]
  rfl

variable [FiniteDimensional ℝ X] [DecidableEq ι]

theorem residual_coeff (ha : IsLocalHom a) (hr : Represents a (chart b v))
    (hc : HasFPowerSeriesAt c v 0) (hc₀ : c 0 = 0)
    {f : X → X} {u : ℕ → X} (hf : AnalyticAt ℝ f 0) (hu : Expands (f ∘ c) u)
    (i : ι) (n : ℕ) :
    coeff n (a (scalar (residual b f i))) = (b.repr (u n) i : ℂ) := by
  obtain ⟨p, hp⟩ := analytic_residual b hf i
  have hp' : HasFPowerSeriesAt (residual b f i) p ((b.equivFunL ∘ c) 0) := by
    rwa [Function.comp_apply, hc₀, map_zero]
  have he := (expands_coeff (hp'.comp (chart_series b hc))).unique
    (hu.map (b.coord i).toContinuousLinearMap) (by
      apply Filter.Eventually.of_forall
      intro t
      simp only [UniqueCFT.Rigidity.Arc.residual, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      rfl)
  rw [scalar_coeff ha hr (chart_zero b hc hc₀) hp, he]
  rfl

/-- The complex entries are fixed by every finite real truncation.
This is a compatibility condition between two coefficient conventions. -/
def Encodes (F : ι → MvPowerSeries ι ℂ) (p : FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ n i, Approx.Same (n+1) (F i) (scalar (residual b (trim p n).sum i))

theorem Encodes.along (h : Encodes b F p) (ha : IsLocalHom a) (hr : Represents a (chart b v))
    (hc : HasFPowerSeriesAt c v 0) (hc₀ : c 0 = 0) (i : ι) (n : ℕ) :
    coeff n (a (F i)) = (b.repr ((p.comp v).coeff n) i : ℂ) := by
  have hp := trim_series p n
  have hp' : HasFPowerSeriesAt (trim p n).sum (trim p n) (c 0) := by rwa [hc₀]
  have he : ((trim p n).comp v).coeff n = (p.comp v).coeff n :=
    comp_congr (fun _ hi => trim_eq hi) (fun _ _ => rfl)
  rw [same_arc ha (h n i) (Nat.lt_succ_self n),
    residual_coeff b ha hr hc hc₀ hp.analyticAt (expands_coeff (hp'.comp hc)), he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
end
