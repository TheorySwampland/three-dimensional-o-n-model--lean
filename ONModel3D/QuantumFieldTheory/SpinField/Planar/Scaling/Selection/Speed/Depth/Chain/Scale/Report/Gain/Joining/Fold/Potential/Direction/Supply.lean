module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every finite exponential box fits along the same selected physical visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Profile

variable (p : Profile v g w Z D hκ r f S χ)

theorem supply (hj : Tendsto j l g) (ha : PositiveScale l α)
    (hr : window α =o[l] fun s => (p.R (j s):ℝ)) (U : ℕ) :
    ∀ᶠ s in l, radius α U s ≤ S (j s) := by
  filter_upwards [hj.eventually p.geometry.large,ha.large,
    (hr.const_mul_left ((U:ℝ)+1)).bound one_pos] with s hs₀ hs₁ hs₂
  have hp := zero_le_one.trans hs₁
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs₂
  have hu : (U:ℝ)*window α s+1 ≤ 2*(p.R (j s):ℝ) := by
    linarith only [hs₁,(le_abs_self _).trans hs₂,Nat.cast_nonneg (α := ℝ) (p.R (j s))]
  have he := (Real.exp_le_exp.mpr hu).trans hs₀.2.2
  rw [Real.exp_add] at he
  have h₁ := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg (α := ℝ) U) hp)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (U*window α s)).le
  exact Nat.ceil_le.mpr (by linarith only [h₁,h₂,he])

theorem displayed :
    ∀ᶠ s in g, ∀ i < 2*p.R s, Update.Ring.Step p.ν v.interior
      (p.q s i) (p.q s (i+1)) (display p.state).choose := by
  have hd := p.compare (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)
  exact Actual.Jet.steps p.geometry p.hh hd.backing.coarse (p.admits.separation p.state)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
