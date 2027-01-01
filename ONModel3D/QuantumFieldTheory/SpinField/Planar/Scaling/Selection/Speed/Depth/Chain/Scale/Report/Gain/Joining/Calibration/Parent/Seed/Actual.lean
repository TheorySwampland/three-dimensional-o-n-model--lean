module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Rule

/-! Combine the private product and the price table for the same menu. -/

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
open Meet.Terminal (rule)
open Slot (scale Mass)

variable {ℓ : ℕ}
    (z : Column X s h hw (scale X.F ℓ).val m j i b k C T)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)

theorem actual (D : Letter.Period.Magnetic.Report.Grading X.F m)
    (hs : Turn.PairedSource sp X z)
    (he : Experiment.Price.Exact sp X s h hw z β) (hv : v ∈ Turn.inputs sp p)
    (hk : Carrier.Tier.Respects β K)
    (hp : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    {Y : A → Mass X.F u} (hy : Symmetry.Spatial.Strong β θ Y)
    (g : Group3) (a : A) :
    let J := letterColumn X z (rule hc 0) p₀
      (Precision.Chart.Child.word ℓ D h.upper h.fit.one θ Y)
    Paired θ g (J a (v 0)) (J (β g a) (v 0)) := by
  refine menu sp X z hs he hv ?_ hp (word h.fit.one h.upper ℓ D hy) g a
  intro k w x
  have hh := equivariant_rule hc hk k (carryWord β k m w) (β k x)
  have hw : (β k).symm ∘ carryWord β k m w ∘ Recovery.Letter.Restart.Symmetry.digit k.1 m = w :=
    (carryWord β k m).symm_apply_apply w
  rw [hw,Equiv.symm_apply_apply] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
