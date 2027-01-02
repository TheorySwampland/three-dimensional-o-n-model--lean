module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Measure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Form a measured step using the same physical sign, scalar, vacuum
and table at both levels. Its two anchor maps are chosen once for each
width and are exact mirror images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Real (exp)
variable {d : ℕ} {r W γ : ℝ}
    (h : Budget M b ha k c D p δ γ L W R Z d C)
    (φ : Convolution.Space M r →ₗ[ℝ] ℝ)
    (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E)
    (a : Carrier.Common E →L[ℝ] ℝ)
    (hd : ‖a‖ ≤ D) (hf : ∀ z, a (f z) = a z)
    (e : Carrier.Common E) (he : ‖e‖ ≤ c)
    (hn : 0 < n) (S : U →L[ℝ] E) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (T : Cell (n*b) → Carrier.Common E →L[ℝ] Carrier.Common E)
    (hq : ∀ j, 1 + ‖S‖*‖P j‖ ≤ D)
    (hu : ∀ i, ‖T i‖ ≤ D * (1 * exp (M.toll A) * 2))

namespace Budget

def stage (h : Budget M b ha k c D p δ γ L W R Z d C)
    (hn : 0 < n) (S : U →L[ℝ] E) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (T : Cell (n*b) → Carrier.Common E →L[ℝ] Carrier.Common E)
    (hq : ∀ j, 1 + ‖S‖*‖P j‖ ≤ D)
    (hu : ∀ i, ‖T i‖ ≤ D * (1 * exp (M.toll A) * 2)) :
    Stage M E U n b ha c D (allowance M b) where
  width := hn
  scale := h.charge.scale
  threshold := h.charge.threshold
  room := h.charge.room.le
  gap := by linarith only [h.charge.room,M.radius_pos]
  S := S
  P := P
  anchor := anchors (n*b) false
  point := T
  cost := hq
  minimum := h.charge.minimum
  factor := zero_lt_one.trans_le h.charge.unit
  slope := le_max_right ..
  unit i := by
    have hd' := zero_le_one.trans h.charge.minimum
    have hb : 1 ≤ allowance M b := le_max_left ..
    exact (hu i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
        (Real.exp_pos _).le) two_pos.le) hd')

def step : Step M E U n b ha k c D (allowance M b) p δ R Z 1 L C where
  x := Reading.record M r ha (Nat.mul_pos hn h.charge.positive) h.charge.positive p D k
    (Sign.action (n*b) ha f) φ
  y := Reading.record M r ha hn h.charge.positive p D k (Sign.action n ha f) φ
  w := h.stage hn S P T hq hu
  a := anchors (n*b)
  q := h.terms _
  m := gauge a (n := n*b) (ha := ha) h.charge.positive h.charge.tick h.charge.power h.charge.unit e he hd
  he := gauge_even a h.charge.positive h.charge.tick h.charge.power h.charge.unit e he hd _ f rfl hf
  take _ := rfl
  blind := scalar_many a

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
