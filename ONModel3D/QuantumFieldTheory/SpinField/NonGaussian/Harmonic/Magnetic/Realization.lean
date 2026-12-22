module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Pair

/-! Realize the given magnetic limits by the original vector field. A refinement used for reconstruction does not change a separated reading or its normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

open Critical (MomentFamily IsSpinLimit)
open QFTInfra.WightmanAxiom (JointDistribution)

structure Realization (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ)
    (F : Spacing → SpinConfiguration 2 → Field 2) where
  pick : ℕ → ℕ
  strict : StrictMono pick
  law : FieldLaw 2
  moments : MomentFamily 2
  wightman : JointDistribution 2 (Fin 2)
  spin : IsSpinLimit ν F (mesh ∘ (v ∘ pick)) law moments wightman

theorem realize (h : Limit.Joint ν η atTop v) (hF : IsNormalized ν F) :
    Nonempty (Realization ν v F) := by
  obtain ⟨p,μ,M,W,hp,_,_,hl⟩ := (Mesh.input_of_free h.free).arbitrary_mesh hF
    (mesh ∘ v) (vanishing h.grows)
  exact ⟨⟨p,hp,μ,M,W,hl⟩⟩

variable (D : Realization ν v F)

theorem Realization.normal_eq (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) :
    normal ν (v ∘ D.pick) = normal ν v :=
  tendsto_nhds_unique (convert_limit (h.restrict D.strict.tendsto_atTop) hη)
    ((convert_limit h hη).comp D.strict.tendsto_atTop)

theorem Realization.located (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hF : IsNormalized ν F) (u : Local ν v l X A) :
    Located D.law (normal ν v) l X A := by
  rw [← D.normal_eq h hη]
  exact (u.comp D.strict.tendsto_atTop).located (h.restrict D.strict.tendsto_atTop)
    hη hF D.spin.convergence

theorem Realization.form_eq (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hF : IsNormalized ν F) (b : Fin 2)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    form (Pair.profile ν atTop v .magnetic) f g =
      (normal ν v)^2 * windowPair D.law b f g := by
  rw [normal_sq h hη]
  have hw := Ratio.tendsto_pair D.spin.convergence (componentTest b f) (componentTest b g)
  have hh := (((Volume.unit_mass h hη).comp D.strict.tendsto_atTop).const_mul 2).mul hw
  exact tendsto_nhds_unique ((discrete_limit h hη hf hg).comp D.strict.tendsto_atTop)
    (hh.congr' (.of_forall fun n => (discrete_pair h.free hF (v (D.pick n)) b hf hg).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
