module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Prior

/-! Test an entire finite set of cut letters under the original spin law.
The priced test can depend on every external cell of the fixed chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open LayerBridge.Exterior (continuous_read)
open Translation (Tilt)
namespace Sample

def readout (a : Sample A m) (H : Word A m → Law A) :
    Reference.Sensor (SpinConfiguration 2) (Word A m) where
  read σ z := (a.base H).start H (read a.layout.region σ) z
  measurable := by
    intro z x
    by_cases hz : z ∈ a.layout.leaf
    · simp only [Rows.start,dite_eq_left hz]
      exact Finset.measurable_fun_prod _ fun d _ =>
        ((a.base H).measurable ⟨z,hz⟩ d (x d)).comp (continuous_read _).measurable
    simp only [Rows.start,dite_eq_right hz]
    exact measurable_const

theorem integrate (a : Sample A m) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (H : Word A m → Law A) (V : Finset Site) (g : (↥V → Word A m) → ℝ) :
    (∫ σ, (Law.array (fun z : ↥V => (a.readout H).read σ z.val)).mean g ∂ν.toMeasure) =
      ∑ x, a.moment ν H V x * g x := by
  let P := a.readout H
  have h (x : ↥V → Word A m) : Integrable
      (fun σ => (Law.array (fun z : ↥V => P.read σ z.val)).mass x) ν.toMeasure := by
    refine (integrable_const (μ := ν.toMeasure) (1:ℝ)).mono' ?_ ?_
    · exact (Finset.measurable_fun_prod _ fun z _ => P.measurable z.val (x z)).aestronglyMeasurable
    refine ae_of_all _ fun σ => ?_
    rw [Real.norm_of_nonneg (Law.positive ..).le]
    exact Law.le_one _ _
  simp only [Law.mean]
  rw [integral_finsetSum _ fun x _ => (h x).mul_const _]
  exact sum_congr rfl fun x _ => integral_mul_const _ _

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {u : ℕ × ℕ → Sample A m} {T : ℕ → Tilt (Word A m)}

omit [MeasurableSingletonClass A] in
theorem Prior.mean (h : Prior u ν H T) (V₀ : Finset Site) :
    ∀ᶠ n in atTop,
      let V := V₀ ∪ (T n).zone
      ∀ g : (↥V → Word A m) → ℝ,
        Tendsto (fun j => ∫ σ,
          (Law.array (fun z : ↥V => ((u (n,j)).readout H).read σ z.val)).mean g
            ∂ν.toMeasure) atTop (𝓝 (Meet.Mixing.mean (T n).base V g)) := by
  filter_upwards [h V₀] with n hn
  intro V g
  simp_rw [integrate]
  exact tendsto_finsetSum _ fun x _ => (hn x).mul_const _

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
