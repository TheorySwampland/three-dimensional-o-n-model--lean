module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

/-! A joint realization can use different coordinates for each outlying cell.
Only the separate errors at fixed volume have to vanish. -/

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

open Translation (Placement Tilt)
open Recovery.Separation.Transfer (Vanishes)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {u : ℕ × ℕ → Sample A m} {T : ℕ → Tilt (Word A m)}
    {P : ℕ → Reference.Sensor (Field 2) (Word A m)}
    {Y : Reader (Word A m)} {Q : FieldLaw 2}

namespace Sample

def Shared (u : ℕ × ℕ → Sample A m) (H : Word A m → Law A)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : FieldLaw 2)
    (P : ℕ → Reference.Sensor (Field 2) (Word A m)) (T : ℕ → Tilt (Word A m)) : Prop :=
  ∀ V : Finset Site, ∀ᶠ n in atTop, ∃ (X : Type) (_ : MeasurableSpace X)
      (ρ : ProbabilityMeasure X) (π : ℕ → X → SpinConfiguration 2) (G : X → Field 2),
    (∀ j, MeasurePreserving (π j) ρ.toMeasure ν.toMeasure) ∧
    MeasurePreserving G ρ.toMeasure Q.toMeasure ∧
    ∀ z ∈ V ∪ (T n).zone, ∀ x : Word A m,
      Vanishes ρ.toMeasure (fun j ξ => (((u (n,j)).readout H).read (π j ξ) z).mass x -
        ((P n).read (G ξ) z).mass x)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem mass_test {X : Type} [MeasurableSpace X]
    (Y : Reference.Sensor X (Word A m)) (z : Site) (x : Word A m) :
    Check (fun σ => (Y.read σ z).mass x) 1 := by
  refine ⟨Y.measurable z x,fun σ => ?_⟩
  rw [abs_of_pos (Law.positive ..)]
  exact Law.le_one _ _

theorem Shared.prior (h : Shared u H ν Q P T) (ha : Placement Q Y P T) :
    Prior u ν H T := by
  intro V
  filter_upwards [h V] with n hn
  obtain ⟨X,hX,ρ,π,G,hp,hG,hc⟩ := hn
  intro x
  rw [ha.base,Reference.Sensor.draw_entries]
  exact Reading.product (ρ := ρ) (I := ↥(V ∪ (T n).zone))
    hp hG (fun i j => mass_test ((u (n,j)).readout H) i.val (x i))
    (fun i => mass_test (P n) i.val (x i)) (fun i => hc i.val i.property (x i))

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
