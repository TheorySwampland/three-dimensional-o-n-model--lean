module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column

/-! On a finite cube the arguments at two rotated sites transform by the full low-band action. Each branch uses the same physical column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Critical
open Slot (Mass Local)
open Eliminate (low bandTurn)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry Acceleration
open Carrier.Spin (carryWord)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (sp : Spectrum Q Δ) (S : Calibration.High.Supply κ Q Δ p d u η)
    {m j i b k : ℕ} {C T : ℝ} {A : Type} [Fintype A]
    {s : Menu.Signal A S.F u Δ σ} {h : Slot.Room S.F u θ (S.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Menu.Column S s h hw r m j i b k C T)
    (ρ : Group3 →* Equiv.Perm A)

local notation "τ" => bandTurn sp.system sp.orthogonal
local notation "L" => low Q Δ p

structure Equivariant : Prop where
  query : ∀ (g : Group3) (x y : Mass S.F u), Same η (Cube.push g x) y →
    S.m.Q y = τ g (S.m.Q x)
  sectionMap : ∀ (g : Group3) (x : L),
    Same η (Cube.push g (S.m.S x)) (S.m.S (τ g x))
  source : ∀ (g : Group3) (x : L),
    Paired θ g (z.source x) (z.source (τ g x))
  probe : ∀ (g : Group3) (w : Word A m) (x : L),
    z.Y.probe (carryWord ρ g m w) (τ g x) = z.Y.probe w x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
