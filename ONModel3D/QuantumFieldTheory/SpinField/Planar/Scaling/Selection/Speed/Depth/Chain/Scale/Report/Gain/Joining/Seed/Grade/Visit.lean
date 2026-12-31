module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Output

/-! A mixed-grade experiment. Extra private records can depend on the
whole word and exterior spins. Once the known record has been fixed,
the new grade is a channel from the true center alone. -/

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

open Shield.Raw (Draw Reading Evidence Weight Probe)

variable {U Y : Type} [MeasurableSpace U] [MeasurableSpace Y] [Fintype Y]
    [MeasurableSingletonClass Y] {Λ : Finset Site} {w : Weight Λ Y}
    {u : Probe Λ Y} {d : Evidence Y}

structure Visit (ν : ProbabilityMeasure Ω) (p : Reference.Letters (F × C))
    (P : Sensor F 0 L) (Q : Sensor C 0 L) (S : Set Site)
    (i : Site) (T : Finset Site) (t N : ℕ) (w : Weight Λ Y) (u : Probe Λ Y)
    (d : Evidence Y) (U : Type) [MeasurableSpace U] where
  extra : Kernel (Word (F × C) N × Ω) U
  [prob : IsMarkovKernel extra]
  fixed : Stays L T extra
  wall : (Word (F × C) N × Ω) × U → Draw Λ Y
  measurable : Measurable wall
  exterior : Outside L T wall
  channel : Kernel ((Word (F × C) N × Ω) × U) (Draw Λ Y)
  [normalized : IsMarkovKernel channel]
  joint : w.law.map (fun z => (d.reading.view z,u.read.view z)) =
    ((samples ν p (mix P Q S) N ⊗ₘ extra) ⊗ₘ channel).map (fun q => (wall q.1,q.2))
  active : ∀ x y, u.known.same (wall x) (wall y) → Active S i t x.1.1 y.1.1
  local_read : ∀ x y, u.known.same (wall x) (wall y) →
    (∀ j ∈ tile 0 L i, x.1.2 j = y.1.2 j) → channel x = channel y

attribute [instance] Visit.prob Visit.normalized

local instance wordDiscrete : DiscreteMeasurableSpace (Word (F × C) N) :=
  ⟨fun s => s.to_countable.measurableSet⟩

local instance pairBorel : StandardBorelSpace (Word (F × C) N × Ω) :=
  @StandardBorelSpace.prod (Word (F × C) N) _ Ω _ (inferInstanceAs
    (StandardBorelSpace (Word (F × C) N))) (inferInstanceAs (StandardBorelSpace Ω))

local instance tapeDiscrete : DiscreteMeasurableSpace Y :=
  ⟨fun s => s.to_countable.measurableSet⟩

local instance : Nonempty Ω := ⟨Stress.Fixed.exterior 0⟩

variable [Nonempty U] [StandardBorelSpace U] [IsProbabilityMeasure w.law]

set_option maxHeartbeats 800000 in
theorem Visit.bound (a : Visit ν p P Q S i T t N w u d U)
    (hν : IsFreeBoundaryState betaChi ν) (h : u.known.Adds d)
    (hz : Check Z B) (hc : Compares P Q S t i T Z) (hi : i ∈ T) :
    (∫ y, u.read.distance (w.posterior d y) (w.posterior u.known y) ∂w.law) ≤
      2 * ∫ x, Z x ∂samples ν p (mix P Q S) N := by
  let k := u.known.reading.view ∘ a.wall
  have hk : Outside L T k := fun x τ hτ => congrArg u.known.reading.view (a.exterior x τ hτ)
  have ht : Reveals L i k a.channel :=
    fun x y hxy => a.local_read x y (Evidence.view_eq.mp hxy)
  have he := cost hk ht hi (fun x y hxy => a.active x y (Evidence.view_eq.mp hxy)) hc u.read
  have hp (E : Evidence Y) (y : Draw Λ Y) :
      ∀ᵐ z ∂w.posterior E y, E.reading.view z = E.reading.view y :=
    (w.stay E y).mono fun _ hy => Evidence.view_eq.mpr hy.symm
  refine le_trans (Grade.bound (P := w.posterior u.known) (Q := w.posterior d)
    d.reading.measurable a.measurable a.joint (invariant hν p P Q S a.fixed)
    (Grade.fixed a.measurable a.exterior) (hz.comp measurable_fst) he
    u.known.reading.measurable (fun y => Evidence.view_eq.mpr (h.same (d.kept y)).symm)
    u.known.reading.repeat_eq (w.stationary _) (hp _)
    (fun y => w.same _ (u.known.kept y).symm) d.reading.repeat_eq (w.stationary _)
    (hp _) (fun y => w.same _ (d.kept y).symm)) ?_
  exact le_of_eq (congrArg (2 * ·) (keep_mean (hz.integrable _) a.extra))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
