module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Physical

/-!
# Positive prediction of the original lattice reading

The tensor includes the physical cell intensity, while the local
reading of a network is in lattice units. The cubic lower bound
extends down to the support radius with its actual ceiling.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- One component works for the whole nonempty interval. The radius
and positive lower bound are uniform in the reporting schedule. -/
theorem network_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ ∀ {U : Network} {f : ℕ → ℝ} {A C J q a δ : ℝ},
      ReportScaleBound f a δ → Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop atTop →
      0 ≤ A → 0 < C → LocalBound ν U f A C J q → CellResponse ν z (physical U f A) →
      ∀ᶠ n : ℕ in atTop, reportRadius f C A n ≤ ⌊ρ * n⌋₊ ∧
        ∃ p, ∀ r ∈ Set.Icc (reportRadius f C A n) ⌊ρ * n⌋₊,
          ε ≤ (n : ℝ) ^ 3 * prediction (probe U f A p n) r := by
  obtain ⟨ρ,ε,R,hρ,hε,hb⟩ := CellResponse.uniform_prediction hν hS h ht
  refine ⟨ρ,ε,hρ,hε,?_⟩
  intro U f A C J q a δ hf hlen hA hC hl hQ
  filter_upwards [hb _ hQ, hl, (hf.tendsto_radius hC hA hlen).eventually_ge_atTop R,
    hf.radius_fits hC hA hlen 1 hρ, eventually_gt_atTop 0] with n hn hlocal hr hfit hn'
  obtain ⟨p,hp⟩ := hn
  rw [one_mul] at hfit
  refine ⟨hfit,p,?_⟩
  rintro r ⟨hrs,hrl⟩
  have hs := dependsOn_box_mono hrs (hlocal.probe_support p)
  have hd : DependsOn (Response.projection (physical U f A) p n) (box r : Set Site) := by
    rw [projection_eq]
    exact fun _ _ he => congrArg (((n : ℝ) ^ 3) * ·) (hs he)
  have he := hp r (hr.trans hrs) hrl hd
  rw [responseTemplate_prediction _ hn', projection_eq, prediction_smul,
    abs_of_nonneg (by positivity)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
