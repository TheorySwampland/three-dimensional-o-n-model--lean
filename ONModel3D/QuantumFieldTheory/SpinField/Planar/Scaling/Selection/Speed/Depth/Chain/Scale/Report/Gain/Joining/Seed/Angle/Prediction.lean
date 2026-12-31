module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Costs
import Mathlib.Tactic.Positivity

/-! The full-box prediction is replaced by the clipped local
prediction from the original experiment via the same shield. -/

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

def Screen (e : Experiment (Word A m) X) (v : Site) (R n ℓ : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, Barrier e.μ.toMeasure (Seed.read e.report v R) (e.law v R)
    (Reflect.slice i (3*ℓ)) (e.energy (v+i) (3*ℓ)) E

namespace Realization

variable {c} {H E d : ℝ} {k : ℕ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shorten (e : Experiment (Word A m) X) (hw : StatisticalMechanics.move i (box (3*ℓ)) ⊆ box R)
    (x : Word (Word A m) R) (v : Site) :
    slice e.μ.toMeasure (Seed.read e.report v R) (Reflect.slice i (3*ℓ)) (Reflect.slice i (3*ℓ) x) =
      conditional e (v+i) (Reflect.slice i (3*ℓ) x) := by
  have he : Shield.Frontier.cell (Seed.read e.report v R) (Reflect.slice i (3*ℓ)) (Reflect.slice i (3*ℓ) x) =
      Shield.Frontier.cell (Seed.read e.report (v+i) (3*ℓ)) id (Reflect.slice i (3*ℓ) x) := by
    ext ω
    simp only [Shield.Frontier.cell,Set.mem_ofPred_eq,read_inside hw,id_eq]
  rw [conditional,Shield.Frontier.slice,Shield.Frontier.slice,he]

theorem predict {R : ℕ} {c : Chart A L m (8*R) u n t ℓ} (s : c.Realization e v)
    (hs : Screen e v (8*R) n ℓ E) (hw : n+3*ℓ ≤ 8*R) (d : ℝ) (hi : i ∈ box n) :
    ∑ x, e.law v (8*R) x * |(∫ σ, c.left (exp (d*(3*ℓ:ℕ))) i x σ ∂(c.posterior x).toMeasure) -
      target (e.prediction d) v ℓ R i x| ≤ 2*exp (d*(3*ℓ:ℕ))*E := by
  have hu := hs i hi (e.value (v+i) d (3*ℓ)) (fun _ _ he => congrArg (clip _) he)
    _ (Real.exp_pos _) (e.test _ _ _)
  simp_rw [shorten e (Reflect.Trial.window_box hi hw)] at hu
  simp_rw [s.left hi]
  exact hu

theorem predicted {R : ℕ} {c : Chart A L m (8*R) u n t ℓ} (s : c.Realization e v)
    (h : c.Joint (e.law v (8*R)) E) (hd : 0 < d)
    (hs : Screen e v (8*R) n ℓ E) (hw : n+3*ℓ ≤ 8*R)
    (hh : ∀ i ∈ box n, (∫ ω, |e.energy (v+i) (3*ℓ) ω|^(k+1) ∂e.μ.toMeasure) ≤ H)
    (he : H/exp (d*(3*ℓ:ℕ))^k ≤ exp (d*(3*ℓ:ℕ))*E) :
    c.Predicted (e.law v (8*R)) (target (e.prediction d) v ℓ R) (exp (d*(3*ℓ:ℕ))) E :=
  ⟨h,Real.one_le_exp (by positivity),fun i hi => (s.clipping hi d (hh i hi)).trans he,
    fun _ hi => s.predict hs hw d hi⟩

end Realization
end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
