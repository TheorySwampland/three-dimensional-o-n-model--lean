module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Selected

/-! Identify every marked menu column at the actual invariant low argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Eliminate (low)
open Support (Space)
open Turn (Paired)
open Acceleration.Bundle (Sheet)
open High (Supply)
open Acceleration.Menu (Column Signal)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Precision.Seed.Bare.Rooted (letterColumn)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (sp : Spectrum Q Δ) (X : Supply κ Q Δ p d u η)
    {m : ℕ} {C σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val} {β : Group3 →* Equiv.Perm A}
    {p₀ : Law A} {v : Sheet Site (low Q Δ p)}

theorem menu (z : Column X s h hw r m j i b k C T)
    {K : Word A m → Law A} {Y : Word A m → Space X.F (r/2) r {0}}
    (hs : Turn.PairedSource sp X z)
    (he : Experiment.Price.Exact sp X s h hw z β) (hv : v ∈ Turn.inputs sp p)
    (hk : ∀ g w a, (K (carryWord β g m w)).mass (β g a) = (K w).mass a)
    (hp : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    (hy : ∀ g w, Paired θ g (Y w) (Y (carryWord β g m w)))
    (g : Group3) (a : A) :
    Paired θ g (letterColumn X z K p₀ Y a (v 0))
      (letterColumn X z K p₀ Y (β g a) (v 0)) := by
  exact paired (f := z.Y.probe) (J := z.source) (v := v 0)
    (hk g) (hp g) (hy g) (fun w => he g w ⟨_,(v 0).property,hv.2 0⟩)
    (hs ⟨_,(v 0).property,hv.2 0⟩ g) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
