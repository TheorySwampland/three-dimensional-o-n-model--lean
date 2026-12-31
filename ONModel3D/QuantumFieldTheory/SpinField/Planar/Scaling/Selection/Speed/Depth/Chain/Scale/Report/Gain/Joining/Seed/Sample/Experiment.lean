module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Record

/-! Read every translated microscopic word on the original weighted
sample, including the spins outside the private book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (continuous_read)
local notation "Check" => Stress.Fixed.Gap.Report.Test
open Seed.Sample (joint tape measurable_tape)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

variable {B U : Type} [Fintype B] [Fintype U] {ν : ProbabilityMeasure Ω} {m : ℕ}
    (a : Volume ν B U m)

open Recovery.Letter (Word)
open Finset

structure Readings where
  value : Site → ℕ → Ω × a.State → ℝ
  zero : ∀ v ω, value v 0 ω = 0
  bound : ∀ v r, ∃ C, Check (value v r) C

def values (v : Site) (R : ℕ) (x : Word (Word B m) R) :=
  ∑ w : a.State, if Seed.read a.input v R w = x then a.experiment.mass w else 0

def seed (g : a.Readings) : Seed.Experiment (Word B m) (Ω × a.State) where
  μ := ⟨a.paid,a.paid_prob⟩
  report := a.input ∘ Prod.snd
  law := a.values
  shown v R := by
    refine ⟨fun s => measurable_snd
      (Set.toFinite ((Seed.read a.input v R) ⁻¹' s)).measurableSet,fun t => ?_⟩
    refine (a.paid_display.law (fun w => t (Seed.read a.input v R w))).trans ?_
    simp only [values,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    rfl
  energy := g.value
  zero := g.zero
  bounded := g.bound

set_option maxHeartbeats 600000 in
theorem event_mean (g : a.Readings) (v : Site) {R : ℕ} (x : Word (Word B m) R)
    {F : Ω × a.State → ℝ} {C : ℝ} (hF : Check F C) :
    (∫ q in Seed.Tilt.event (a.seed g) v x, F q ∂a.paid) =
      ∫ σ, (a.book.law (LayerBridge.Exterior.read a.region σ)).mean
        (fun w => a.tilt.factor (tape a.region (σ,w)) /
          (∫ z, a.tilt.factor z ∂a.base.law) *
            (if Seed.read a.input v R w = x then F (σ,w) else 0)) ∂ν.toMeasure := by
  have hs := Seed.Tilt.event_known (a.seed g) v x
  rw [← integral_indicator hs]
  let f := (Seed.Tilt.event (a.seed g) v x).indicator F
  have he : Check f (max C 0) := by
    refine ⟨hF.1.indicator hs,fun q => ?_⟩
    unfold f
    by_cases h : q ∈ Seed.Tilt.event (a.seed g) v x
    · rw [Set.indicator_of_mem h]
      exact (hF.2 _).trans (le_max_left _ _)
    rw [Set.indicator_of_notMem h,abs_zero]
    exact le_max_right _ _
  refine (a.paid_mean he).trans (integral_congr_ae (.of_forall fun σ => ?_))
  apply congrArg (a.book.law _).mean
  funext w
  refine congrArg₂ (· * ·) rfl ?_
  unfold f Set.indicator
  exact if_congr Iff.rfl rfl rfl

variable [MeasurableSpace B] [MeasurableSingletonClass B]

def unweighted : Reference.Letters (Word B m) :=
  ProbabilityMeasure.map ⟨a.priorLaw,a.priorLaw_prob⟩ (fun x => a.input x.2)

omit [MeasurableSingletonClass B] in
theorem paid_eq {T : Translation.Tilt (Word B m)} {t : ℝ}
    (h : ∀ η w, a.tilt.factor (η,w) = Translation.weight T t (a.input w))
    (g : a.Readings) :
    (a.seed g).μ.toMeasure = a.priorLaw.tilted
      (fun ω => Real.log (Translation.weight T t ((a.seed g).report ω))) := by
  change a.paid = _
  unfold paid
  congr 1
  funext x
  exact congrArg Real.log (h _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
end
