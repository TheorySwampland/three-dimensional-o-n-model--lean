module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Stand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Projection

/-! Extract a tape within the actual input chart. Surjectivity of
the represented word follows by filling the unused part of the
initial private table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}

def letters (D : Layout m) (v : Site) (R : ℕ) (x : D.State A U) :=
  Angle.flat (Seed.read D.input v R x)

theorem onto (h : ∀ i ∈ box R, v+i ∈ D.leaf) :
    Function.Surjective (letters (A := A) (U := U) D v R) := by
  intro x
  let y := group A R m x
  let e := Extract.place h
  let a := Function.extend e y (fun _ => Classical.ofNonempty)
  let u : D.State A U := Joining.Experiment.Extends.pad a
  refine ⟨u,?_⟩
  have he : Seed.read D.input v R u = y := by
    funext i
    change D.input u (v+i.val) = _
    rw [D.input_eq u (h i.val i.property)]
    change a (e i) = _
    exact e.injective.extend_apply _ _ _
  rw [letters,he,Angle.flat]
  exact (group A R m).symm_apply_apply x

def translation (m L : ℕ) (v : Site) := Stress.Fixed.Construction.Mesh.Root.Block.center 0 L (width m • v)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]

def chart (h : ∀ i ∈ box R, v+i ∈ D.leaf)
    (hf : Fits Γ D.region (translation m L v)) :
    Project D.region (D.State A U) A (combine R m) Γ :=
  hf.project (onto h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
