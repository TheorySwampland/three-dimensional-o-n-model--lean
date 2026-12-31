module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Bound

/-! Conditional resampling of a finite set of true cells, with the word
and its exterior angles fixed, preserves the unweighted sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N t : ℕ} {i : Site} {T : Finset Site} {P : Sensor A 0 L}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}

def redraw (P : Sensor A 0 L) (N : ℕ) (T : Finset Site) :
    Kernel (Word A N × Ω) (Word A N × Ω) where
  toFun q := (resample P q.1 T q.2).toMeasure.map (Prod.mk q.1)
  measurable' := by
    refine measurable_from_prod_countable_right fun x => ?_
    exact (Measure.measurable_map _ measurable_prodMk_left).comp
      (Stress.Fixed.Construction.Posterior.measurable_conditioned_measure (P.code x)
        (P.measurable_code x) 0 (region 0 L T))

instance : IsMarkovKernel (redraw P N T) := by
  refine ⟨fun q => ?_⟩
  change IsProbabilityMeasure ((resample P q.1 T q.2).toMeasure.map (Prod.mk q.1))
  infer_instance

theorem mean (q : Word A N × Ω) {F : Word A N × Ω → ℝ} (hf : Measurable F) :
    (∫ z, F z ∂redraw P N T q) = ∫ τ, F (q.1,τ) ∂(resample P q.1 T q.2).toMeasure :=
  integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable

theorem invariant (hν : IsFreeBoundaryState betaChi ν) (p : Reference.Letters A)
    (P : Sensor A 0 L) (N : ℕ) (T : Finset Site) :
    redraw P N T ∘ₘ samples ν p P N = samples ν p P N := by
  let K := redraw P N T
  let μ := samples ν p P N
  refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).mp ?_
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Check f 1 := ⟨measurable_const.indicator hS,fun x => by
    by_cases h : x ∈ S <;> simp [f,h]⟩
  have he : (∫ z, f z ∂K ∘ₘ μ) = ∫ x, ∫ z, f z ∂K x ∂μ :=
    Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ) (η := K) (hf.integrable _)
  rw [← integral_indicator_one hS,← integral_indicator_one hS]
  refine he.trans ?_
  change _ = ∫ x, f x ∂μ
  rw [Measure.integral_compProd ((hf.averaged K).integrable μ),
    Measure.integral_compProd (hf.integrable μ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  unfold K
  simp_rw [mean _ hf.1]
  exact Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
    (free_isGibbs hν) _ (hf.comp measurable_prodMk_left)

def Keeps {Y : Type} (L : ℕ) (T : Finset Site) (d : Word A N × Ω → Y) : Prop :=
  ∀ (q : Word A N × Ω) (τ : Ω), (∀ j, index 0 L j ∉ T → τ j = q.2 j) → d (q.1,τ) = d q

theorem stays {Y : Type} [MeasurableSpace Y] [MeasurableEq Y]
    {d : Word A N × Ω → Y} (hd : Measurable d) (h : Keeps L T d) (x : Word A N × Ω) :
    ∀ᵐ z ∂redraw P N T x, d z = d x := by
  change ∀ᵐ z ∂(resample P x.1 T x.2).toMeasure.map (Prod.mk x.1), d z = d x
  rw [ae_map_iff measurable_prodMk_left.aemeasurable (measurableSet_eq_fun hd measurable_const)]
  exact resample_fixed.mono fun τ ht => h x τ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
