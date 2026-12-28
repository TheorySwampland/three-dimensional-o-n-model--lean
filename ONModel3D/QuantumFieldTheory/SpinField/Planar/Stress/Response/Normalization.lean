module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Normalization

/-! A sufficient criterion for constant normalization using two separated
magnetic windows and the change of scale of the true response. No rate is needed
for the convergence of the measured reference factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {L : ℕ → Response.Test → ℝ} {c : Part → ℕ → ℝ}

/-- The two response coefficients in S1–2 converge to the inverses of the
measured constants. The lattice limits use the original magnetic field. -/
theorem IsLatticeStressTensor.constant_of_response
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ)
    (hw : Response.TrueWard μ Δ L) (hr : Response.Replaced ν S Δ B z D c L)
    {e : Part → ℕ → ℝ}
    (hstep : ∀ p, ∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n →
      |c p m - c p n| * D.factor p n ≤ e p n)
    (he : ∀ p, Summable (fun j : ℕ => e p (2 ^ j))) :
    ∃ l, HasConstantNormalization ν S z Δ B G T D l ∧
      ∀ p, Tendsto (c p) atTop (𝓝 (l p)⁻¹) :=
  h.constant_of_dyadic hS (Response.tendsto_products hS h.continuum hm hΔ
    (h.limits Response.mesh Response.mesh_vanishing).1 hw hr) hstep he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
