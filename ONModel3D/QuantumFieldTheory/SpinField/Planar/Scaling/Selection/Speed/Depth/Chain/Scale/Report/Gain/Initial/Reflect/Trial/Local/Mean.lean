module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Reserve
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local replacement of a spin density has a small relative error
when measured on the true joint sample. The rate does not depend on
the order in which the cells are visited. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {T : Finset Site} {i : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

omit [Nonempty A] in
theorem posterior_stays (hν : IsFreeBoundaryState betaChi ν) (P : Sensor A 0 L)
    (T : Finset Site) (y : Word A R) {F : Ω → ℝ} {B : ℝ} (hF : Test F B) :
    (∫ σ, ∫ τ, F τ ∂(resample P y T σ).toMeasure ∂P.posterior ν R y) =
      ∫ σ, F σ ∂P.posterior ν R y :=
  Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
    (free_isGibbs hν) _ hF

omit [Nonempty A] in
theorem joint_stays (hν : IsFreeBoundaryState betaChi ν) (P : Sensor A 0 L)
    (p : Reference.Letters A) (T : Finset Site) {F : Word A R × Ω → ℝ} {B : ℝ} (hF : Test F B) :
    (∫ q, ∫ τ, F (q.1,τ) ∂(resample P q.1 T q.2).toMeasure ∂samples ν p P R) =
      ∫ q, F q ∂samples ν p P R := by
  have hf (y : Word A R) : Test (fun σ => F (y,σ)) B := hF.comp measurable_prodMk_left
  have hG : Test (fun q : Word A R × Ω => ∫ τ, F (q.1,τ) ∂(resample P q.1 T q.2).toMeasure) B :=
    ⟨measurable_from_prod_countable_right fun y => (resample_test (hf y)).1,fun q => (hf q.1).mean _⟩
  rw [Measure.integral_compProd (hG.integrable _),Measure.integral_compProd (hF.integrable _)]
  exact integral_congr_ae (.of_forall fun y => posterior_stays hν P T y (hf y))

theorem step_error_test (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) :
    ∃ B, Test (fun q : Word A R × Ω => |stepRatio P μ t T i q.1 q.1 q.2 - 1|) B := by
  obtain ⟨B,hB⟩ := stepRatio_bounds h μ t T i
  refine ⟨B+1,measurable_from_prod_countable_right fun y => ((hB y y).1.1.sub_const 1).abs,fun q => ?_⟩
  rw [abs_abs]
  exact (abs_sub _ _).trans (add_le_add ((hB q.1 q.1).1.2 q.2) abs_one.le)

/-- The first absolute moment of the relative error. -/
theorem step_error (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L R t : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {κ δ : ℝ} {i : Site} {T : Finset Site},
      Reported ν p P κ δ → δ ≤ δ₀ → 16 ≤ t → move i (box t) ⊆ box R → i ∈ T → T ⊆ box R →
        (∫ q, |stepRatio P (samples ν p P R) t T i q.1 q.1 q.2 - 1| ∂samples ν p P R) ≤
          C*(1+(t:ℝ))^2*Real.exp (-(c*t)) := by
  obtain ⟨δ₀,C,c,hδ₀,hC,hc,hcmp⟩ := key_compare hν
  refine ⟨δ₀,2*C,c,hδ₀,by positivity,hc,?_⟩
  intro A _ _ _ _ L R t P p κ δ i T h hδ ht hR hi hT
  let μ := samples ν p P R
  let K := completion μ L t T i
  obtain ⟨Z,⟨B,hZ⟩,_,hmean,hpair⟩ := hcmp h hδ ht hR hi hT
  obtain ⟨_,he⟩ := step_error_test h μ t T i
  rw [← joint_stays hν P p T he]
  have hm := hZ.averaged K
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((hZ.integrable μ).add (hm.integrable μ)) ?_).trans ?_
  · filter_upwards [completion_fixed μ L t T i] with q hq
    exact step_deviation h hi hT q hZ hq (hpair q)
  rw [integral_add' (hZ.integrable μ) (hm.integrable μ)]
  have heq : (∫ q, ∫ q', Z q' ∂K q ∂μ) = ∫ q, Z q ∂μ := completion_mean L t T i hZ
  rw [heq]
  exact (add_le_add hmean hmean).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
