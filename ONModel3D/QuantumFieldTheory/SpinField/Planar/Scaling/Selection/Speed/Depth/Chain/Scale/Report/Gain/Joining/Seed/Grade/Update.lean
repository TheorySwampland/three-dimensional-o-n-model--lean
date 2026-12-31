module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Update

/-! Keep all private observations based on the active reports and
unchanged angles. On the larger sample, each resampling step fixes
the wall observation pointwise almost surely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open Finset StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
open Recovery.Layer.Band (domain)
open Tier (mix)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {L N t : ℕ} {i : Site} {T : Finset Site} {S : Set Site}
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {ν : ProbabilityMeasure Ω}

variable [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
    [MeasurableSingletonClass C] {p : Reference.Letters (F × C)}
    {Z : Word (F × C) N × Ω → ℝ} {B : ℝ}

open Shield.Raw (Reading)
open Shield.Frontier (Bounded Reads)
variable {U Y : Type} [MeasurableSpace U] [MeasurableSpace Y]
variable {r k : (Word (F × C) N × Ω) × U → Y} {V : Reading Y} {E : Kernel (Word (F × C) N × Ω) U} [IsMarkovKernel E]
    {D : Kernel ((Word (F × C) N × Ω) × U) Y} [IsMarkovKernel D]

def Stays (L : ℕ) (T : Finset Site) (E : Kernel (Word (F × C) N × Ω) U) : Prop :=
  ∀ (q : Word (F × C) N × Ω) (τ : Ω), (∀ j, index 0 L j ∉ T → τ j = q.2 j) → E (q.1,τ) = E q

def Outside (L : ℕ) (T : Finset Site) (r : (Word (F × C) N × Ω) × U → Y) : Prop :=
  ∀ (x : (Word (F × C) N × Ω) × U) (τ : Ω), (∀ j, index 0 L j ∉ T → τ j = x.1.2 j) →
    r ((x.1.1,τ),x.2) = r x

def update (P : Sensor F 0 L) (Q : Sensor C 0 L) (S : Set Site) (N : ℕ) (T : Finset Site)
    (U : Type) [MeasurableSpace U] :
    Kernel ((Word (F × C) N × Ω) × U) ((Word (F × C) N × Ω) × U) :=
  Hit.redraw (mix P Q S) N T ∥ₖ Kernel.id

instance : IsMarkovKernel (update P Q S N T U) := by
  unfold update
  infer_instance

theorem applied (x : (Word (F × C) N × Ω) × U) :
    update P Q S N T U x = (resample (mix P Q S) x.1.1 T x.1.2).toMeasure.map
      (fun τ => ((x.1.1,τ),x.2)) := by
  unfold update
  rw [retain]
  exact Measure.map_map measurable_prodMk_right measurable_prodMk_left

theorem fixed [MeasurableEq Y] (hr : Measurable r) (h : Outside L T r) (x : (Word (F × C) N × Ω) × U) :
    ∀ᵐ y ∂update P Q S N T U x, r y = r x := by
  rw [applied,ae_map_iff (show Measurable (fun τ : Ω => ((x.1.1,τ),x.2)) from
    measurable_prodMk_left.prodMk measurable_const).aemeasurable
    (measurableSet_eq_fun hr measurable_const)]
  exact resample_fixed.mono fun τ hτ => h x τ hτ

theorem invariant (hν : IsFreeBoundaryState betaChi ν) (p : Reference.Letters (F × C))
    (P : Sensor F 0 L) (Q : Sensor C 0 L) (S : Set Site) (he : Stays L T E) :
    update P Q S N T U ∘ₘ (samples ν p (mix P Q S) N ⊗ₘ E) =
      samples ν p (mix P Q S) N ⊗ₘ E := by
  refine keep (Hit.invariant hν p (mix P Q S) N T) ?_
  intro x
  change ∀ᵐ y ∂(resample (mix P Q S) x.1 T x.2).toMeasure.map (Prod.mk x.1), E y = E x
  have hh : MeasurableSet {y : Word (F × C) N × Ω | y.1 = x.1 ∧ ∀ j, index 0 L j ∉ T → y.2 j = x.2 j} := by
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((measurable_pi_apply j).comp
          (measurable_snd : Measurable (Prod.snd : (Word (F × C) N × Ω) → Ω))) measurable_const)
  have hi := (ae_map_iff (μ := (resample (mix P Q S) x.1 T x.2).toMeasure)
    (measurable_prodMk_left (x := x.1)).aemeasurable hh).mpr
      (resample_fixed.mono fun τ hτ => ⟨rfl,hτ⟩)
  filter_upwards [hi] with y hy
  rw [show y = (x.1,y.2) from Prod.ext hy.1 rfl]
  exact he x y.2 hy.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
