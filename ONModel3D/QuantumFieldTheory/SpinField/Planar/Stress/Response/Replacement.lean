module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Small

/-! The replacement of the true response by its two reference stencils.
All measurements and factors are evaluated at the same integer scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {Δ B : ℝ} {D : Calibration} {p : Part}
    {Y : Part → ℕ → Observable} {c : Part → ℕ → ℝ}

/-- Prediction after subtracting the leading fixed polarization. -/
def residual (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (p : Part) (Y : ℕ → Observable) (r : ℕ → ℝ) (n : ℕ) : Observable :=
  responseTemplate Y n - r n • base Δ B z D p

private theorem residual_identity (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hD : ∀ n, 0 < D.factor p n) {n : ℕ} (hn : 0 < n)
    {F : ℕ → Observable} {r : ℕ → ℝ}
    (hR : IntegrableProbe p (residual Δ B z D p F r n)) (u : Test) :
    measured ν z n u p (F n) - r n * D.factor p n * reference ν S Δ B z D n u p =
      measured ν z n u p (scaled (residual Δ B z D p F r) n) := by
  have hu : Integrable (r n • base Δ B z D p) ν.toMeasure :=
    ((template_bounded Δ B z (D.base p) (polarization p)).smul _).integrable ν
  have hx : Integrable (responseTemplate F n) ν.toMeasure := by
    simpa only [residual, sub_add_cancel] using (hR.integrable_state hν).add hu
  rw [scaled, measured_smul, residual, measured_sub hν hx hu, measured_smul,
    reference_measured hS, ← responseTemplate_scale F hn, measured_smul,
    multiplier, mesh_val hn, inv_inv, resolution_mesh hn]
  have hne := (hD n).ne'
  field_simp
  ring

/-- Projected three-box control and the residual estimate (4) give the
whole lattice variation required in the two Ward identities. -/
theorem replaced_of_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hcal : Calibrated ν Δ B z D) (h : ThreeBox ν z)
    (hs : ∀ p, Small p (residual Δ B z D p (Y p) (c p))) :
    Replaced ν S Δ B z D c (latticeReading ν z Y) := by
  obtain ⟨_, _, hD⟩ := hcal
  intro u
  have he (p : Part) : Tendsto (fun n =>
      measured ν z n u p (Y p n) - c p n * D.factor p n * reference ν S Δ B z D n u p)
      atTop (𝓝 0) := by
    refine ((hs p).tendsto_measured hν h u).congr' ?_
    filter_upwards [(hs p).1, eventually_gt_atTop 0] with n hR hn
    exact (residual_identity hν hS (hD p).1 hn hR u).symm
  have ht := (he .diagonal).add (he .shear)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  dsimp only [combine, latticeReading]
  exact sub_add_sub_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
