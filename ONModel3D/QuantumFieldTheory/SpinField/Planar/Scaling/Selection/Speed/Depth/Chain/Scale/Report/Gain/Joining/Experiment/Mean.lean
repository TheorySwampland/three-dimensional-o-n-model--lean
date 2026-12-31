module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Estimate

/-! Compare trial and reference probabilities in mean. Every term on the
right is measured against the original spin state. -/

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

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Reading (tip spread)

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

omit [Nonempty A] in
private theorem integrable_mass {P : SpinConfiguration 2 → Law A}
    (x : A) (h : Measurable (fun σ => (P σ).mass x)) :
    Integrable (fun σ => (P σ).mass x) ν.toMeasure := by
  refine Integrable.of_bound h.aestronglyMeasurable 1 (.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (Law.positive ..).le]
  exact Law.le_one _ _

theorem estimate_mean (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hk : k ≤ a.depth) (hz : z ∈ a.layout.leaf)
    (P : SpinConfiguration 2 → Site → Law A)
    (hp : ∀ i y, Measurable (fun σ => (P σ i).mass y)) (x : Word A m) :
    (∫ σ, |((a.readout H).read σ z).mass x -
      (Law.array (fun d => ((push (fun _ => H))^[k] (P σ)) (child m z d))).mass x| ∂ν.toMeasure) ≤
      (Fintype.card (Word A m):ℝ)^k * ∑ d, ∑ p : Fin k → ↥(box m), ∑ y,
        ∫ σ, |(a.rawReader H k σ (tip m k (child m z d) p)).mass y -
          (P σ (tip m k (child m z d) p)).mass y| ∂ν.toMeasure := by
  let F (d : ↥(box m)) (p : Fin k → ↥(box m)) (y : A) (σ : SpinConfiguration 2) :=
    |(a.rawReader H k σ (tip m k (child m z d) p)).mass y -
      (P σ (tip m k (child m z d) p)).mass y|
  have hi (d p y) : Integrable (F d p y) ν.toMeasure :=
    ((integrable_mass (P := fun σ => a.rawReader H k σ (tip m k (child m z d) p))
      y (a.raw_measurable H _ _ _)).sub
      (integrable_mass (P := fun σ => P σ (tip m k (child m z d) p)) y (hp _ _))).abs
  have h₁ (d p) : Integrable (fun σ => ∑ y, F d p y σ) ν.toMeasure :=
    integrable_finsetSum _ fun y _ => hi d p y
  have h₂ (d) : Integrable (fun σ => ∑ p, ∑ y, F d p y σ) ν.toMeasure :=
    integrable_finsetSum _ fun p _ => h₁ d p
  have h₃ : Integrable (fun σ => ∑ d, ∑ p, ∑ y, F d p y σ) ν.toMeasure :=
    integrable_finsetSum _ fun d _ => h₂ d
  refine (integral_mono_of_nonneg (.of_forall fun σ => abs_nonneg _)
    (h₃.const_mul ((Fintype.card (Word A m):ℝ)^k))
    (.of_forall fun σ => a.estimate H hk hz σ (P σ) x)).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun d _ => h₂ d)]
  refine congrArg (_ * ·) (sum_congr rfl fun d _ => ?_)
  rw [integral_finsetSum _ (fun p _ => h₁ d p)]
  exact sum_congr rfl fun p _ => integral_finsetSum _ (fun y _ => hi d p y)

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
