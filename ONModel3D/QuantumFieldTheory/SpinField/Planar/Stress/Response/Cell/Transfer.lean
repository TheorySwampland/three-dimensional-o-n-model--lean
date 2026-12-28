module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Ward

/-! Inversion of the two Ward readings using actual cell values. The
finite-mesh determinant absorbs the change of the test in the reference
term without requiring a bound on the unknown normalization factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {p : Part} {Y : ℕ → Observable} {u : Test}

variable {Q : Microscopic} {c : Part → ℕ → ℝ}

/-- Choose one support margin for each fixed velocity test. -/
def detector (n : ℕ) (u : Test) : Test := (Classical.choice (exists_buffer u)).family n

theorem tendsto_replacement (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hcal : Calibrated ν Δ B z D) (h : ThreeBox ν z) {F : Part → ℕ → Observable}
    (hs : ∀ p, Small p (residual Δ B z D p (F p) (c p))) (u : Test) :
    Tendsto (fun n => latticeReading ν z F n (detector n u) -
      combine (fun n u => reference ν S Δ B z D n (detector n u))
        (fun p n => c p n * D.factor p n) n u) atTop (𝓝 0) := by
  obtain ⟨_, _, hD⟩ := hcal
  let d := Classical.choice (exists_buffer u)
  have he (p : Part) : Tendsto (fun n =>
      measured ν z n (d.family n) p (F p n) -
        c p n * D.factor p n * reference ν S Δ B z D n (d.family n) p)
      atTop (𝓝 0) := by
    refine (d.tendsto_measured (hs p) hν h).congr' ?_
    filter_upwards [(hs p).1, eventually_gt_atTop 0] with n hR hn
    exact (residual_identity hν hS (hD p).1 hn hR (d.family n)).symm
  have ht := (he .diagonal).add (he .shear)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  dsimp only [combine, latticeReading]
  exact sub_add_sub_comm ..

/-- Both factors in the response are determined by the original
cell-averaged Ward estimate at positive macroscopic separation. -/
theorem WardLimit.tendsto_products (hw : WardLimit ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ)
    (ht : IsConformalStressTensor μ K Δ B G T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ)
    (hsep : Separated ν Δ B z D (correlations G) mesh)
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hX : ∀ p, ∀ᶠ n in atTop, IntegrableProbe p (projection Q p n))
    (hcal : Calibrated ν Δ B z D) (h : ThreeBox ν z)
    (hs : ∀ p, Small p (residual Δ B z D p (projection Q p) (c p))) (p : Part) :
    Tendsto (fun n => c p n * D.factor p n) atTop (𝓝 1) := by
  let d (u : Test) := Classical.choice (exists_buffer u)
  refine (detects_reading ht hm hΔ).solve
    (B := fun n u => reference ν S Δ B z D n (detector n u))
    (b := fun p n => c p n * D.factor p n)
    (fun u => (d u).tendsto_reference hS ht hsep) (fun u => ?_) p
  rw [reading_sum ht.insertion ht.ward u]
  have he := ((d u).tendsto_latticeReading hw hν hS hl ht hsep hc hX).sub
    (tendsto_replacement hν hS hcal h hs u)
  rw [sub_zero] at he
  exact he.congr fun _ => sub_sub_cancel _ _

/-- After calibrating the factors, the same microscopic estimate holds for
point samples. This conclusion compares the two kinds of lattice tests in
the limit and makes no assumption on the speed of that comparison. -/
theorem WardLimit.microscopic (hw : WardLimit ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ)
    (ht : IsConformalStressTensor μ K Δ B G T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ)
    (hsep : Separated ν Δ B z D (correlations G) mesh)
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hX : ∀ p, ∀ᶠ n in atTop, IntegrableProbe p (projection Q p n))
    (hcal : Calibrated ν Δ B z D) (h : ThreeBox ν z)
    (hs : ∀ p, Small p (residual Δ B z D p (projection Q p) (c p))) :
    MicroscopicWard ν S z Q := by
  intro u
  have ha := hw.tendsto_products hν hS hl ht hm hΔ hsep hc hX hcal h hs
  have hb (p : Part) := (ha p).mul (Response.tendsto_reference hS ht hsep u p)
  have he := (hb .diagonal).add (hb .shear)
  rw [one_mul, one_mul, reading_sum ht.insertion ht.ward u] at he
  have hL := ((replaced_of_small hν hS hcal h hs u).add he).sub
    (Response.tendsto_variation hS hl ht.insertion ht.ward u)
  rw [zero_add, sub_self] at hL
  apply hL.congr'
  filter_upwards [hc, hX .diagonal, hX .shear] with n hn hd hf
  have hJ (p : Part) : Integrable (projection Q p n) ν.toMeasure := by
    cases p
    · exact hd.integrable_state hν
    · exact hf.integrable_state hν
  rw [combine, sub_add_cancel, latticeReading_eq hν hS hn.1 hn.2 hJ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
