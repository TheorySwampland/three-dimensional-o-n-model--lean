module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply

/-! A pair of adjacent physical readings on a single visit. The
measured table and every stopping wall use the very same sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine one)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline Measured table)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {κ A X : Type} [Fintype κ] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m D : ℕ} {d : ℝ} {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}

structure Sample (hν : IsFreeBoundaryState betaChi ν)
    (b : Book κ) [FiniteDimensional ℝ (low Q b.base d)]
    (e : OrthonormalBasis κ ℝ (low Q b.base d)) (R : Spacing) (B : ℕ)
    (A₀ C b₀ : ℝ) (n₀ L₀ : ℕ) (ψ : RealTest) (g : Tag.Gain) (ξ τ : ℝ)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    (q : ℕ → ℤ → Letters (A × Tag.Bits)) (θ η : ℝ)
    (hbase : ∀ i t, Baseline U i t) (z : ℕ × ℕ)
    (V : Sensor (A × Tag.Bits) 0 D) (W : Sensor (A × Tag.Bits) 0 (combine m D)) : Prop where
  large : L₀ ≤ D
  cover : (width m:ℝ)^z.2 ≤ R.val*width D
  height : ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ, (B:ℝ)^i*r.val ≤ (width m:ℝ)^z.2 →
    let t := Layout.wall D B R r i
    n₀ ≤ t ∧ Height.Effective e ν A₀ C b₀ B t
      (Short.inner hν R b.unit b.base b.left t) (Short.outer hν R b.unit b.base b.right t)
  parent : W = (one V m (Meet.Terminal.rule hc)).output
  fine : Exchange.Reads ν ψ g ξ τ β V (q z.1 (-(z.2:ℤ)))
  coarse : Exchange.Reads ν ψ g ξ τ β W (q z.1 (-(z.2:ℤ)+1))
  first : Restore.Passive hc V z.2 θ
  second : Restore.Passive hc V z.2 η
  measured (x : X) : Measured V ν (table (U := U) (hbase z.1 (-(z.2:ℤ)))
    (Layout.domain m z.2) x)
  repeated : Repeated D V.read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical
end
