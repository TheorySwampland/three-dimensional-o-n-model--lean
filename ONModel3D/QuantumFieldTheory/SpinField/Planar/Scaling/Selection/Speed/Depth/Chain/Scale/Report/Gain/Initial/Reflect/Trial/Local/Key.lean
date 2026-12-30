module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Factor.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Factor.Bound
public import Mathlib.Probability.Kernel.CondDistrib
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split

/-! Retain the nearby letters and nearby previously sampled spins.
Drawing a completion with this information preserves the joint law. -/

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

local instance : Nonempty Ω := ⟨Stress.Fixed.exterior 0⟩

variable {A : Type} [Nonempty A] {R L t : ℕ} {i : Site} {T : Finset Site}

/-- All the information available to a local spin update. -/
def key (L t : ℕ) (T : Finset Site) (i : Site) (q : Word A R × Ω) : Word A R × Ω :=
  (fun j => if j.val ∈ move i (box t) then q.1 j else Classical.arbitrary A,
   fun x => if index 0 L x ∈ move i (box t) \ T then q.2 x else Stress.Fixed.exterior 0 x)

theorem key_eq {y z : Word A R} {σ τ : Ω}
    (hx : ∀ j ∈ move i (box t), extend y j = extend z j)
    (hσ : ∀ x, index 0 L x ∈ move i (box t) \ T → σ x = τ x) :
    key L t T i (y,σ) = key L t T i (z,τ) := by
  refine Prod.ext (funext fun j => ?_) (funext fun x => ?_)
  · by_cases he : j.val ∈ move i (box t)
    · simpa only [key,ite_eq_left he,Carrier.extend,dite_eq_left j.property] using hx j.val he
    simp only [key,ite_eq_right he]
  by_cases he : index 0 L x ∈ move i (box t) \ T
  · simp only [key,ite_eq_left he,hσ x he]
  simp only [key,ite_eq_right he]

theorem key_same {q q' : Word A R × Ω} (h : key L t T i q = key L t T i q') :
    (∀ j ∈ move i (box t), extend q.1 j = extend q'.1 j) ∧
      ∀ x, index 0 L x ∈ move i (box t) \ T → q.2 x = q'.2 x := by
  constructor
  · intro j hj
    by_cases hR : j ∈ box R
    · simpa only [key,ite_eq_left hj,Carrier.extend,dite_eq_left hR] using congrFun (congrArg Prod.fst h) ⟨j,hR⟩
    simp only [Carrier.extend,dite_eq_right hR]
  intro x hx
  simpa only [key,ite_eq_left hx] using congrFun (congrArg Prod.snd h) x

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_key (L t : ℕ) (T : Finset Site) (i : Site) :
    Measurable (key (A := A) (R := R) L t T i) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) (Measurable.of_eval fun x => ?_)
  · by_cases he : j.val ∈ move i (box t)
    · simpa only [ite_eq_left he,Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : Word A R × Ω → Word A R))
    simp only [ite_eq_right he]
    exact measurable_const
  by_cases he : index 0 L x ∈ move i (box t) \ T
  · simpa only [ite_eq_left he,Function.comp_def] using (measurable_pi_apply x).comp
      (measurable_snd : Measurable (Prod.snd : Word A R × Ω → Ω))
  simp only [ite_eq_right he]
  exact measurable_const

local instance wordDiscrete : DiscreteMeasurableSpace (Word A R) :=
  ⟨fun s => s.to_countable.measurableSet⟩

local instance pairBorel : StandardBorelSpace (Word A R × Ω) :=
  @StandardBorelSpace.prod (Word A R) _ Ω _ (inferInstanceAs (StandardBorelSpace (Word A R)))
    (inferInstanceAs (StandardBorelSpace Ω))

/-- Refill the observation after hiding all information except the key. -/
def completion (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (L t : ℕ)
    (T : Finset Site) (i : Site) : Kernel (Word A R × Ω) (Word A R × Ω) :=
  (condDistrib id (key L t T i) μ).comap _ (measurable_key L t T i)

instance (L t : ℕ) (T : Finset Site) (i : Site) : IsMarkovKernel (completion μ L t T i) := by
  unfold completion
  infer_instance

theorem completion_congr (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    {q q' : Word A R × Ω} (h : key L t T i q = key L t T i q') :
    completion μ L t T i q = completion μ L t T i q' :=
  congrArg (condDistrib id (key L t T i) μ) h

theorem completion_fixed (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (L t : ℕ)
    (T : Finset Site) (i : Site) : ∀ᵐ q ∂μ, ∀ᵐ q' ∂completion μ L t T i q,
      key L t T i q = key L t T i q' := by
  let k := key (A := A) (R := R) L t T i
  have hk : Measurable k := measurable_key ..
  refine ae_of_ae_map hk.aemeasurable (p := fun w => ∀ᵐ q' ∂condDistrib id k μ w, w = k q') ?_
  refine Measure.ae_ae_of_ae_compProd (p := fun p => p.1 = k p.2) ?_
  rw [compProd_map_condDistrib hk.aemeasurable measurable_id.aemeasurable]
  exact (ae_map_iff (hk.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))).mpr (.of_forall fun _ => rfl)

theorem completion_mean (L t : ℕ) (T : Finset Site) (i : Site) {F : Word A R × Ω → ℝ} {B : ℝ}
    (hF : Test F B) :
    (∫ q, ∫ q', F q' ∂completion μ L t T i q ∂μ) = ∫ q, F q ∂μ := by
  let k := key (A := A) (R := R) L t T i
  have hk : Measurable k := measurable_key ..
  let K := condDistrib id k μ
  have hK : K ∘ₘ μ.map k = μ :=
    (condDistrib_comp_map hk.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  have hi : Integrable F (K ∘ₘ μ.map k) := hK.symm ▸ hF.integrable μ
  rw [Measure.comp_eq_comp_const_apply] at hi hK
  refine Eq.trans (integral_map hk.aemeasurable (hF.averaged K).1.aestronglyMeasurable).symm ?_
  exact (Kernel.integral_comp hi).symm.trans (by rw [hK])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
