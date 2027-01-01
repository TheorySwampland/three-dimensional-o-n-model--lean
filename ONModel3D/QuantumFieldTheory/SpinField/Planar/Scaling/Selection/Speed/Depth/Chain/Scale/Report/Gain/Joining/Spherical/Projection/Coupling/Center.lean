module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtraction of the frozen vacuum coordinate. The high kernel is
fixed exactly, and the full operator price is uniform in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mark (negative)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Projection.Carrier (pure)
open Acceleration (motion)
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (flow_contract UnitRadius)

local notation "B" => X.F.ratio.val

variable {z : Point 2} {v : Table.Map X.F.Tone}
    {T : Carrier.Common (Mass X.F u) →L[ℝ] Carrier.Common (Mass X.F u)}
    {C : ℝ}

def read : W →L[ℝ] ℝ := (Coordinate.mass X X.base).comp Carrier.regular

def subtractVacuum (M : Model F) (n : ℕ) : W →L[ℝ] W :=
  1 - (read X).smulRight (empty M X.F u η n)

theorem center_apply (y : W) :
    subtractVacuum X M n y = y - Coordinate.mass X X.base y.1.1 • empty M X.F u η n := rfl

theorem center_norm {c : ℝ} (hc : ‖empty M X.F u η n‖ ≤ c) (y : W) :
    ‖subtractVacuum X M n y‖ ≤ (1+‖read X‖*c) * ‖y‖ := by
  have h₀ := (norm_nonneg _).trans hc
  change ‖y - read X y • empty M X.F u η n‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  exact (add_le_add le_rfl (mul_le_mul ((read X).le_opNorm y) hc (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

theorem centered_mem (ρ : Spacing) (S : low Q Δ p →L[ℝ] Mass X.F u)
    (P : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p)
    {δ : ℝ} {i : Cell n} {y : Carrier.Common (Mass X.F u)}
    (hy : y ∈ compatible M X.m.a δ η ρ S P {i}) :
    subtractVacuum X M n y ∈ compatible M X.m.a δ η ρ S P {i} :=
  (compatible M X.m.a δ η ρ S P {i}).sub_mem hy
    ((compatible M X.m.a δ η ρ S P {i}).smul_mem _ (empty_mem S P))

theorem center_high (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    (y : W) (hy : X.m.Q y.1.1 = 0) : subtractVacuum X M n y = y := by
  rw [center_apply,← Coordinate.mass_eq X sp hp,hy,map_zero,zero_smul,sub_zero]

theorem centered_high (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    (h : Measured.Law X (N Graph) m v C z T) (y : W) (hy : X.m.Q y.1.1 = 0) :
    ‖T (subtractVacuum X M n y)‖ ≤ C*(B^m)^(-d)*‖y‖ := by
  rw [center_high X sp hp y hy]
  exact h.high y hy

theorem centered_bound (h : Measured.Law X (N Graph) m v C z T) (hd : 0 ≤ d)
    {c : ℝ} (hc : ‖empty M X.F u η n‖ ≤ c) (y : W) :
    ‖T (subtractVacuum X M n y)‖ ≤ limitCost X C * (1+‖read X‖*c) * ‖y‖ := by
  rw [mul_assoc]
  exact (T.le_of_opNorm_le (uniform X h hd) _).trans (mul_le_mul_of_nonneg_left
    (center_norm X hc y) (by have := h.nonneg; unfold limitCost; positivity))

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
