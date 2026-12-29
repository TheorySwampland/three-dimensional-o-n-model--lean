module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Eighth

/-! Integrate a bounded test of the extended record first over
the arriving independent noise and the current hidden state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

open ProbabilityTheory

def before (p : Data I (K ⊕ L)) : Data I K := (p.1,p.2 ∘ Sum.inl)

omit [Fintype K] [Fintype L] [Fintype I] [DecidableEq I] in
theorem measurable_before : Measurable (before (I := I) (K := K) (L := L)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (Sum.inl i)).comp measurable_snd)

def arrive (p : Data I K) (q : Sample SpinSpace L) : Data I (K ⊕ L) :=
  extend p (report (B.scalar S p.1) q)

omit [Fintype K] in
theorem measurable_arrive :
    Measurable (Function.uncurry (arrive (K := K) B S)) := by
  refine measurable_fst.fst.prodMk (Measurable.of_eval fun i => ?_)
  cases i with
  | inl k => exact (measurable_pi_apply k).comp measurable_fst.snd
  | inr l =>
    change Measurable fun z : Data I K × Sample SpinSpace L =>
      report (B.scalar S z.1.1) z.2 l
    simp only [report,Heat.read,one_smul,Pi.add_apply]
    exact ((B.measurable_test (K := K) S l).comp
      (measurable_fst.prodMk measurable_snd.fst)).add
        ((measurable_pi_apply l).comp measurable_snd.snd)

def predict (f : Data I (K ⊕ L) → ℝ) (p : Data I K) :=
  ∫ q, f (arrive B S p q) ∂(A.family g S p).toMeasure.prod (Heat.noise L)

variable {f : Data I (K ⊕ L) → ℝ}

theorem predict_bounded (hf : Bounded f) : Bounded (predict A B g S f) := by
  let D : Kernel (Data I K) SpinSpace := ⟨fun p => (A.family g S p).toMeasure,
    A.measurable_family g S⟩
  have hD : IsMarkovKernel D := ⟨fun p => (A.family g S p).property⟩
  have hm := (hf.meas.comp (measurable_arrive (K := K) B S)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := D.prod (Kernel.const (Data I K) (Heat.noise L)))
  simp only [Kernel.prod_apply,Kernel.const_apply] at hm
  obtain ⟨M,hM⟩ := hf.bound
  exact ⟨hm.measurable,M,fun _ => abs_mean _ fun _ => hM _⟩

theorem predict_integral (hf : Bounded f) :
    (∫ p, predict A B g S f p ∂(A.joint g S).toMeasure) =
      ∫ p, f p ∂((A.join B).joint g S).toMeasure := by
  rw [A.extend_integral B g S (hf.integrable _)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hm : Measurable (fun y : L → ℝ => extend p y) := by
    refine measurable_const.prodMk (Measurable.of_eval fun i => ?_)
    cases i with
    | inl k => exact measurable_const
    | inr l => exact measurable_pi_apply l
  dsimp only
  have hmf : Measurable (fun y : L → ℝ => f (extend p y)) := hf.meas.comp hm
  rw [Heat.observed,integral_map (Heat.measurable_read (B.input_cont S p.1).measurable 1).aemeasurable
    hmf.aestronglyMeasurable]
  rfl

variable {w : Data I K → ℝ}

theorem predict_contract (hw : Bounded w) (hf : Bounded f) :
    (∫ p, |w p * predict A B g S f p| ∂(A.joint g S).toMeasure) ≤
      ∫ p, |w (before p) * f p| ∂((A.join B).joint g S).toMeasure := by
  have hl := ((hw.comp (measurable_before (L := L))).mul hf).abs
  rw [← predict_integral A B g S hl]
  refine integral_mono ((hw.mul (predict_bounded A B g S hf)).abs.integrable _)
    ((predict_bounded A B g S hl).integrable _) ?_
  intro p
  dsimp only [predict]
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
