module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Query

/-! Transfer the full-band query between two different sites through the same recurrent state. -/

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

set_option maxHeartbeats 1200000
variable {x y : Mass X.F u} {g : Group3}
    (hxy : ∀ n, rotate sp e g (X.m.r (X.h.advance n x)) = X.m.r (X.h.advance n y))
include hxy

theorem impulse_map (n : ℤ) : rotate sp e g (source (drive x) n) = source (drive y) n := by
  simp only [← X.m.denominator_base,relay_equation X.h X.m.v X.m.r X.m.a X.m.invertible,
    Line.move_apply,sub_zero]
  rcases le_or_gt n 0 with h|h
  · simp only [(positive_causal X.h X.m.a).before x h,(positive_causal X.h X.m.a).before y h,
      map_zero]
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, n = (l:ℤ)+1 := ⟨(n-1).toNat,by omega⟩
  rw [(positive_causal X.h X.m.a).single x l,(positive_causal X.h X.m.a).single y l]
  simp only [_root_.smul_apply,map_smul,hxy]

theorem query_map (hf : ∀ g y, X.m.f (rotate sp e g y) = φ g (X.m.f y))
    (hg : ∀ g y, X.m.g (φ g y) = rotate sp e g (X.m.g y)) :
    X.m.Q y = turn g (X.m.Q x) := by
  let G := (φ g).toContinuousLinearEquiv.toContinuousLinearMap
  have hG (w : space Q Δ) : G (X.m.t w) = X.m.t (G w) := radial_turn sp X g 1 w
  have hh : G (R₀ (drive x) 0) = R₀ (drive y) 0 := by
    refine state_map X.m.control (mul_pos X.m.positive X.h.radius).le X.m.radius X.m.unit
      (drive x) (drive y) hG (fun n => ?_) 0
    rw [dual_map X.m.control (G := G) (R := rotate sp e g) (hf g) (hg g),
      impulse_map sp e X hxy]
  symm
  apply Subtype.ext
  change φ g (-(X.m.π (R₀ (drive x) 0)).val) = -(X.m.π (R₀ (drive y) 0)).val
  rw [map_neg,X.projection]
  exact congrArg Neg.neg ((action_starProjection sp.system sp.orthogonal p g _).trans
    (congrArg (low Q Δ p).starProjection hh))

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
