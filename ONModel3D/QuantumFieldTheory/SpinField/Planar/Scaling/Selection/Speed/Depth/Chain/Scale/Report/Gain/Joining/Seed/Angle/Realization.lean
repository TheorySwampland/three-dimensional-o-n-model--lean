module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Clip
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The finite angular chart and the site predictions use the same
weighted sample, translated to the required local origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

open Shield.Frontier (slice cell Display)
variable {X : Type} [MeasurableSpace X] {e : Experiment (Word A m) X} {v i : Site}

def conditional (e : Experiment (Word A m) X) (v : Site) (x : Word (Word A m) R) :=
  slice e.μ.toMeasure (Seed.read e.report v R) id x

structure Realization (c : Chart A L m R u n t ℓ) (e : Experiment (Word A m) X) (v : Site) where
  spin : X → Ω
  measurable : Measurable spin
  law : ∀ x, (conditional e v x).map spin = (c.posterior x).toMeasure
  raw : ∀ i ∈ box n, ∀ᵐ ω ∂e.μ.toMeasure,
    c.raw i (Seed.read e.report v R ω) (spin ω) = e.energy (v+i) (3*ℓ) ω

namespace Realization

variable {c}

theorem identify (s : c.Realization e v) (hi : i ∈ box n) (x : Word (Word A m) R)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ σ, f (c.raw i x σ) ∂(c.posterior x).toMeasure) =
      ∫ ω, f (e.energy (v+i) (3*ℓ) ω) ∂conditional e v x := by
  rw [← s.law]
  refine (integral_map (μ := conditional e v x) s.measurable.aemeasurable
    (hf.comp (c.raw_measurable i x)).aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  unfold conditional Shield.Frontier.slice
  refine Measure.ae_smul_measure ?_ _
  have hm := (e.shown v R).known_cell id x
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (s.raw i hi)] with ω hω he
  change Seed.read e.report v R ω = x at hω
  rw [hω] at he
  exact congrArg f he

theorem left (s : c.Realization e v) (hi : i ∈ box n) (x : Word (Word A m) R) (d : ℝ) :
    (∫ σ, c.left (exp (d*(3*ℓ:ℕ))) i x σ ∂(c.posterior x).toMeasure) =
      ∫ ω, e.value (v+i) d (3*ℓ) ω ∂conditional e v x :=
  s.identify hi x (clip (exp (d*(3*ℓ:ℕ)))) (measurable_const.max (measurable_const.min measurable_id))

theorem clipping (s : c.Realization e v) (hi : i ∈ box n) (d : ℝ)
    {k : ℕ} {H : ℝ} (hh : (∫ ω, |e.energy (v+i) (3*ℓ) ω|^(k+1) ∂e.μ.toMeasure) ≤ H) :
    ∑ x, e.law v R x * ∫ σ, |c.raw i x σ - c.left (exp (d*(3*ℓ:ℕ))) i x σ| ∂(c.posterior x).toMeasure ≤
      H/exp (d*(3*ℓ:ℕ))^k := by
  let F := e.energy (v+i) (3*ℓ)
  let G := e.value (v+i) d (3*ℓ)
  obtain ⟨_,hf⟩ := e.bounded (v+i) (3*ℓ)
  have hu : Integrable (fun ω => |F ω - G ω|) e.μ.toMeasure :=
    ((hf.integrable _).sub ((e.test _ _ _).integrable _)).abs
  refine le_trans ?_ ((average_le (e.shown v R) id hu (fun _ => abs_nonneg _)).trans
    (Seed.clipped (Real.exp_pos _) hf hh))
  refine le_of_eq (sum_congr rfl fun x _ => congrArg (e.law v R x * ·) ?_)
  exact s.identify hi x (fun a => |a - clip (exp (d*(3*ℓ:ℕ))) a|)
    (measurable_id.sub (measurable_const.max (measurable_const.min measurable_id))).abs

end Realization
end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
