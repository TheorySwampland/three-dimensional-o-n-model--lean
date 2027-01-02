module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Companion
import Mathlib.Tactic.Positivity

/-! Fit a bounded local companion using the mounted microscopic
letters. Their two coordinates then agree on the actual initial column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower Channel
open Footprint Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ Δ)]
    (X : Supply κ Q Δ p d u η)
    (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    (j : SeedPair M sp f μ₀) (ev : Coordinate.Even X)
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
local notation "d₀" => Coordinate.graph X sp ev
local notation "a₀" => Channel.center X sp ev
local notation "o₀" => Channel.full X sp ev
local notation "a₁" => Channel.minus X sp ev
local notation "f₀" => Measured.positive X sp hp a₀ o₀ j
local notation "f₁" => Measured.magnetic X sp hp a₁ j
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ε α γ : ℝ} {r : Cost k}
    (o : Projection.Section (Mass X.F u) W)
    (h : ε^2 = 1) (A : V →L[ℝ] low Q Δ p)
    (y : Tower.Course (Table.Map X.F.Tone) V W)

local notation "G" => N Graph
local notation "L" => Carrier.Common E

variable {μ : ℝ} {l : ℕ}
    (g : Arm.Geometry M μ) (he : μ = 4*M.radius) (mesh : Patch.Mesh M μ l)

local notation "δ" => dimension X.o η v
local notation "times" => (‖j.sample Δ‖+1)
local notation "R₀" => (V →L[ℝ] sheet ε)

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem letter [CompleteSpace V]
    (w : Mode X sp j ev o h A y r K H α γ b n v e)
    (hv : Coupling.Visible j g he δ) (hf : times * (2*‖y.q‖) ≤ H) :
    ∃ J : Cell l → W →L[ℝ] sheet ε, (∀ i, ‖J i‖ ≤ H) ∧
      ∀ i x, (split o h).push (pack J i (Carrier.pure (y.j v x))) =
        Coupling.initial j g he mesh i δ (A x) := by
  let Y : Cell l → R₀ := fun i => (axis h).pull.comp ((j.picture g he mesh i δ).comp A)
  have hy (i : Cell l) : ‖Y i‖ ≤ times := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine (contract h _).trans ?_
    exact ((j.picture g he mesh i δ).le_of_opNorm_le (hv.cost _ _ _) (A x)).trans_eq
      (by rw [w.cost])
  obtain ⟨P,_,hc,_⟩ := w.estimate
  obtain ⟨J,hJ⟩ := Carrier.fit y.q (y.j v) Y hc.initial.correction hy
  refine ⟨J,fun i => (hJ i).1.trans hf,fun i x => ?_⟩
  let q := Orientation.choose i
  have hs : Polarity.neg (j.picture g he mesh q δ (A x)) =
      ε • j.picture g he mesh q δ (A x) := by rw [hv.sign,w.sign,map_smul]
  have hp : (axis h).push (Y q x) = j.picture g he mesh q δ (A x) :=
    (signed h).project h hs
  have hr : (axis h).push (side ε i (Y q x)) = Reflected.side i (j.picture g he mesh q δ (A x)) :=
    congrArg (Reflected.side i) hp
  rw [pack_apply,(hJ _).2,rotate_apply,Coupling.initial_apply]
  change ((o.push (y.j v x),(axis h).push (side ε i (Y q x))),
      (axis h).push (side ε i 0)) = _
  rw [w.initial,hr,map_zero,map_zero]
  rfl

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
