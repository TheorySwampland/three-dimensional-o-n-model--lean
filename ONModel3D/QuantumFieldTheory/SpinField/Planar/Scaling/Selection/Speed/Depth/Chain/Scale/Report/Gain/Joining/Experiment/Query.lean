module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RotationMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FixedState

/-! Each exterior impulse of the reweighted table determines the sector of the low reading. The auxiliary two-sided state is compared via its bounded recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Selection.Network.Flow.Slot (Mass Line)
open Calibration.High (base state relay positive_causal relay_equation)
local notation "γ₀" => (X.F.ratio.val^3)
local notation "a₀" => (X.m.a * γ₀)
local notation "drive" => (relay X.h X.m.a X.m.v X.m.r)
local notation "source" => (base X.m.t X.m.f X.m.g X.m.D a₀)
local notation "R₀" => (state (a₀ • X.m.t) X.m.f X.m.g X.m.D)
local notation "φ" => (action sp.system sp.orthogonal)

def ExteriorFixed (x : Mass X.F u) :=
  ∀ (g : Group3) (n : ℕ), rotate sp e g (X.m.r (X.h.advance n x)) =
    X.m.r (X.h.advance n x)

theorem impulse_turn {x : Mass X.F u} (hx : ExteriorFixed sp e X x)
    (g : Group3) (n : ℤ) :
    rotate sp e g (source (drive x) n) = source (drive x) n := by
  rw [← X.m.denominator_base,relay_equation X.h X.m.v X.m.r X.m.a X.m.invertible,
    Line.move_apply,sub_zero]
  rcases le_or_gt n 0 with h|h
  · rw [(positive_causal X.h X.m.a).before x h,map_zero,map_zero]
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, n = (l:ℤ)+1 := ⟨(n-1).toNat,by omega⟩
  rw [(positive_causal X.h X.m.a).single,_root_.smul_apply,map_smul,map_smul,hx]

theorem query_turn (hf : ∀ g y, X.m.f (rotate sp e g y) = φ g (X.m.f y))
    (hg : ∀ g y, X.m.g (φ g y) = rotate sp e g (X.m.g y))
    {x : Mass X.F u} (hx : ExteriorFixed sp e X x) :
    (X.m.Q x).val ∈ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed sp.system sp.orthogonal := by
  intro g
  let G := (φ g).toContinuousLinearEquiv.toContinuousLinearMap
  have hG (y : space Q Δ) : G (X.m.t y) = X.m.t (G y) := radial_turn sp X g 1 y
  have hh : G (R₀ (drive x) 0) = R₀ (drive x) 0 :=
    fixed_state X.m.control (mul_pos X.m.positive X.h.radius).le X.m.radius X.m.unit
      (drive x) hG (fun n => fixed_dual X.m.control (hf g) (hg g) (impulse_turn sp e X hx g n)) 0
  change φ g (-(X.m.π (R₀ (drive x) 0)).val) = -(X.m.π (R₀ (drive x) 0)).val
  rw [map_neg,X.projection]
  exact congrArg Neg.neg ((action_starProjection sp.system sp.orthogonal p g _).trans
    (congrArg (low Q Δ p).starProjection hh))

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
