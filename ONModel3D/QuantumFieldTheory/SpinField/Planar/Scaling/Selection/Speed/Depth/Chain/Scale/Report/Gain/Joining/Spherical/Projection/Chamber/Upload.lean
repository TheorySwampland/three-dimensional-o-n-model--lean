module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Start
import Mathlib.Tactic.Positivity

/-! After inclusion the microscopic component of the tower is the
true pressure input. The possible companion is supported only at this width. -/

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

open Pressure.Grid (canvas)
open Finset

variable [CompleteSpace W] {a : ℝ} (ha : 0 ≤ a) (hk : 1+H ≤ k)

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem upload [CompleteSpace V]
    (w : Mode X sp j ev o h A y r K H α γ b n v e)
    (hv : Coupling.Visible j g he δ) (hf : times * (2*‖y.q‖) ≤ H) :
    ∃ (J : ∀ t, Cell t → W →L[ℝ] sheet ε) (hJ : ∀ t i, ‖J t i‖ ≤ H),
      let f := field ha J hJ hk l
      ∀ x : Cell l → V,
        inclusion ha J hJ hk (split o h) l
          (f.c.put _ f.u (fun i => Carrier.pure (y.j v (x i)))) =
          Coupling.start j g he mesh δ ha (Projection.bundle (fun _ => A) x) := by
  obtain ⟨J,hJ,hx⟩ := letter X sp j ev o h A y g he mesh w hv hf
  obtain ⟨B,hB,e₀⟩ := expand J hJ (le_trans (by positivity) hf)
  refine ⟨B,hB,fun x => ?_⟩
  rw [Canvas.put_apply,map_sum,Coupling.start_apply]
  refine sum_congr rfl fun i _ => ?_
  change each (canvas l ha) (split o h).push
    ((canvas l ha).inject ℝ _ {i} (pack (B l) i (Carrier.pure (y.j v (x i))))) = _
  rw [e₀,each_on,hx]
  rfl

omit [FiniteDimensional ℝ (low Q Δ Δ)] [CompleteSpace W] in
theorem input_bound (w : Mode X sp j ev o h A y r K H α γ b n v e) :
    ‖Projection.bundle (fun _ : Cell l => A)‖ ≤ 1 :=
  Projection.bundle_bound zero_le_one fun _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x =>
      (w.cost x).trans_le (by rw [one_mul]))

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
