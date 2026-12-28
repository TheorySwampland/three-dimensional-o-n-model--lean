module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation

/-! Analytic generators for the integral closure from equality of
transverse zero sets on formal complex arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open MvPolynomial Selection.Valuation UniqueCFT.Rigidity.Arc

variable {ι : Type} [Fintype ι]

/-- At each order one may choose a fresh family of equations with
convergent coefficients. The direction variables are coefficients of
the transverse velocity, indexed from zero. -/
def AnalyticProbe (F : ι → MvPowerSeries ι ℂ) : Prop :=
  ∀ n : ℕ, ∃ S : Set (AnalyticDirection ι n),
    ∀ a : MvPowerSeries ι ℂ →ₐ[ℂ] PowerSeries ℂ, IsLocalHom a →
    ∀ v : ι × Fin n → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (v i) = 0) →
      ((∀ i, ∀ j ≤ n, eval₂Hom a.toRingHom v (coefficientPolynomial n j (F i)) = 0) ↔
        ∀ p ∈ S, eval₂Hom a.toRingHom v (map (inclusion ι) p) = 0)

theorem AnalyticProbe.transverse {F : ι → MvPowerSeries ι ℂ} (h : AnalyticProbe F) (n : ℕ) :
    Transverse F n := by
  obtain ⟨S,hs⟩ := h n
  exact Probe.transverse_of_directions S hs

theorem real_generators_of_probe [DecidableEq ι] {F : ι → MvPowerSeries ι ℝ}
    (he : AnalyticProbe (fun i => complexSeries ι (F i))) :
    ∃ r : ℕ, ∃ h : Fin r → (ι → ℝ) → ℝ, (∀ k, AnalyticAt ℝ (h k) 0) ∧
      ∀ x, x ∈ Ideal.span (Set.range fun k => scalar (h k)) ↔
        Dependent (fun i => complexSeries ι (F i)) x :=
  real_generators_of_transverse he.transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
