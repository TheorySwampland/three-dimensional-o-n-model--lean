module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Law
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Conditional samples of the experiment on one entire grouped
record. The conditional measures are taken on the actual sample space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Real (exp)
open Angle (Exterior)

open Shield.Frontier (cell Display)
open Angle.Chart (conditional)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat tilt)

variable [Nonempty A] {X : Type} [MeasurableSpace X]
    (e : Experiment (Word A m) X)

def event (v : Site) (x : Word (Word A m) R) : Set X :=
  {ω | Seed.read e.report v R ω = x}

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem event_known (v : Site) (x : Word (Word A m) R) : MeasurableSet (event e v x) :=
  (e.shown v R).known_cell id x

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem event_mass (v : Site) (x : Word (Word A m) R) :
    e.μ.toMeasure.real (event e v x) = e.law v R x := by
  change e.μ.toMeasure.real (Shield.Frontier.cell (Seed.read e.report v R) id x) = _
  rw [(e.shown v R).mass]
  simp only [Trace.mass,id_eq,sum_filter,sum_ite_eq',mem_univ,ite_true]

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem event_integral (v : Site) (x : Word (Word A m) R) (hx : 0 < e.law v R x) (F : X → ℝ) :
    e.law v R x * (∫ ω, F ω ∂conditional e v x) = ∫ ω in event e v x, F ω ∂e.μ.toMeasure := by
  change e.law v R x * (∫ ω, F ω ∂(e.μ.toMeasure (event e v x))⁻¹ •
    e.μ.toMeasure.restrict (event e v x)) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  change e.law v R x * ((e.μ.toMeasure.real (event e v x))⁻¹ * _) = _
  rw [event_mass,mul_inv_cancel_left₀ hx.ne']

def jointRead (spin : X → Ω) (v : Site) (R : ℕ) (ω : X) :=
  (flat (Seed.read e.report v R ω),spin ω)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem joint_measurable {spin : X → Ω} (hs : Measurable spin) (v : Site) (R : ℕ) :
    Measurable (jointRead e spin v R) :=
  (show Measurable (fun ω => flat (Seed.read e.report v R ω)) from
    fun s _ => (e.shown v R).known (flat ⁻¹' s)).prodMk hs

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem average {spin : X → Ω} (hs : Measurable spin)
    (hv : ∀ x, 0 < e.law v R x) {F : Word A (combine R m) × Ω → ℝ} {B : ℝ}
    (hf : Stress.Fixed.Gap.Report.Test F B) :
    (∫ y, F y ∂e.μ.toMeasure.map (jointRead e spin v R)) =
      ∑ x, e.law v R x * ∫ σ, F (flat x,σ) ∂(conditional e v x).map spin := by
  rw [integral_map (joint_measurable e hs v R).aemeasurable hf.1.aestronglyMeasurable]
  have hi (x : Word (Word A m) R) : Integrable (fun ω => F (flat x,spin ω)) e.μ.toMeasure :=
    (hf.comp (measurable_const.prodMk hs)).integrable _
  have he (x : Word (Word A m) R) :
      e.law v R x * (∫ σ, F (flat x,σ) ∂(conditional e v x).map spin) =
      ∫ ω, (event e v x).indicator (fun ω => F (flat x,spin ω)) ω ∂e.μ.toMeasure := by
    have hm : Measurable (fun σ => F (flat x,σ)) :=
      hf.1.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hs.aemeasurable hm.aestronglyMeasurable,event_integral e v x (hv x),
      integral_indicator (event_known e v x)]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun x _ => (hi x).indicator (event_known e v x))]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [sum_eq_single_of_mem _ (mem_univ (Seed.read e.report v R ω))]
  · exact (Set.indicator_of_mem (show ω ∈ event e v (Seed.read e.report v R ω) from rfl) (fun τ => F (flat (Seed.read e.report v R ω),spin τ))).symm
  intro y _ hy
  exact Set.indicator_of_notMem (show ω ∉ event e v y from Ne.symm hy) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt
end
