module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Same low response and high decay for the oriented physical
operator. The increase of the common constant is independent of level and stride. -/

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

local notation "τ₀" => (X.m.a*X.F.ratio.val^3)

open Projection.Carrier (enter leave pure)
open Projection.Orientation (offset)
open Slot (dimension)

variable (S : low Q Δ p →L[ℝ] Mass X.F u)
    (h : Patch.Link M K (X.m.a*X.F.ratio.val^3) s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) H s n)
    (v : Table.Map X.F.Tone) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 2)
    (x : Cell (n*b))

local notation "a₀" => h.outlet q hδ hd
local notation "parent" => Cell.parent h.pos x
local notation "z₀" => offset K parent x
local notation "D" => point X h q v δ S (lookup X a₀) (lookup X a) x
local notation "R" => Patch.edge X h a₀ a (Orientation.choose x) z₀ v δ

local notation "C₀" => toll X S M K τ₀ H s
local notation "B₀" => (X.F.ratio.val^(m+1))

theorem tracks (hS : ∀ y, X.m.Q (S y) = y) (hH : 0 ≤ H)
    {C : ℝ} (hw : Patch.Prepared X M K H s m v C) (hv : dimension X.o η v = δ) :
    Carrier.Tracks X.m.Q X.m.S (Acceleration.motion X.m (m+1))
      (Band.deliver X (m+1) v z₀) D (C₀^2*C) (B₀^(-d)) := by
  have ht := hw.tracks h a₀ a (Orientation.choose x) z₀
  rw [hv] at ht
  have hτ : 0 < τ₀ := mul_pos X.m.positive (pow_pos X.F.ratio.property _)
  have hC := zero_le_one.trans hw.one
  have h₁ : 1 ≤ C₀ := toll_one X S hτ hH
  have h₀ := zero_le_one.trans h₁
  have hr : 0 ≤ B₀^(-d) := (Real.rpow_pos_of_pos (pow_pos X.F.ratio.property _) _).le
  refine ⟨mul_nonneg (sq_nonneg _) hC,fun y => ?_,fun y hy => ?_,fun y => ?_⟩
  · rw [edge_pure,orient_apply]
    exact ht.pure_read y
  · have hh : X.m.Q (slide X S a₀ x y).1.1 = 0 := (slide_read X S a₀ x hS y).trans hy
    rw [edge]
    refine (recover_bound X S a parent hτ hH _).trans ?_
    calc
      _ ≤ C₀ * (C * B₀^(-d) * ‖slide X S a₀ x y‖) :=
        mul_le_mul_of_nonneg_left (ht.high _ hh) h₀
      _ ≤ C₀ * (C * B₀^(-d) * (C₀ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (slide_bound X S a₀ x hτ hH y) (mul_nonneg hC hr)) h₀
      _ = _ := by ring
  rw [edge_pure,orient_norm]
  refine (ht.low y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact le_mul_of_one_le_left hC (one_le_pow₀ h₁)

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
