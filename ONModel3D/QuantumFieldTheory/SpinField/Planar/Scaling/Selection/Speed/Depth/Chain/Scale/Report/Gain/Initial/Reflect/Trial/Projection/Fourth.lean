module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Projection.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Translate

/-! A fourth moment on the full joint law gives a common cutoff
cost for every translate used by the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Spin (joint)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Uniform fourth moment at each anchor, under the true law. -/
def Fourth (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (ℓ n R : ℕ) (K : ℝ) : Prop :=
  ∀ i ∈ box n, (∫ q, |rungAt ν P ℓ i q.1 q.2|^4 ∂samples ν p P R) ≤ K

/-- First moment of the difference between the conditional mean and
the finite potential at one anchor. -/
def Predicted (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (f : ∀ k, Word A k → ℝ) (ℓ n R : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, (∑ x : Word A R, entries p (box R) x *
    |(∫ σ, rungAt ν P ℓ i x σ ∂P.posterior ν R x) - fieldAt f (3*ℓ) i x|) ≤ E

theorem fourth_of_joint (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hℓ : 64 ≤ ℓ) (hR : n+3*ℓ ≤ R) {K : ℝ}
    (hk : (∫ q, |lift (rung P (level ν L (gen L)) ℓ) q|^4 ∂joint (reader P) ν) ≤ K) :
    Fourth ν p P ℓ n R K := by
  intro i hi
  let F := rung P (level ν L (gen L)) ℓ
  let G := carry L i F
  have hf : Local (ℓ+1+7) F := (rung_centered h ℓ).toLocal
  have hg : Local R G := (hf.carry hi).mono (by omega)
  obtain ⟨B,hB⟩ := hg.word_test
  have ht : Stress.Fixed.Gap.Report.Test
      (fun q : Word A R × Ω => |G (Carrier.extend q.1) q.2|^4) (B^4) := by
    refine ⟨hB.1.abs.pow_const 4,fun q => ?_⟩
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB.2 q) 4
  refine (h.integral ht).symm.trans_le ?_
  refine Eq.trans_le ?_ ((moment_carry hν h hf i 4).trans_le hk)
  exact integral_congr_ae (.of_forall fun q =>
    congrArg (fun x : ℝ => |x|^4) (hg.eq_lift q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
