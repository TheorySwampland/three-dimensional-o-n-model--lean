module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Pitch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Printed

/-! The change in magnetic leg units is scalar on every original
letter, even in the presence of an arbitrary marked exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Letter

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)
open Atlas (Cell Resolution)
open Atlas.Column (Index)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c σ₀) (k : ℕ) (s : Resolution) (N : ℕ)

local notation "U" => low Q Δ p
local notation "I" => Index Q Δ p
local notation "Y" => Cell (s.width N)
local notation "Z" => Fin (s.count N)
local notation "R" => Micro.action sp p j.scale
local notation "L" => (Atlas.number (s.width N))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Network.Flow.Slot (Local)
open Atlas.Column (windowRadius)
open Mixed (Graph)
open Mark (Leg word token)
open QFTInfra.Foundation (Point radius)

variable {K : ℝ} (hscale : σ₀ = (128*K)⁻¹) (g : Arm.Geometry M K)
    (l : Patch.Mesh M K (s.width N)) (i : Fin (s.count N))
    (w : Local X.F u)

local notation "ρ" => (l.pitch g)
local notation "x₀" => L i

open Mixed.Terminal (Same law_single)
open Critical.Interaction (Kernel)
open Finset

include hscale

theorem pin (H : Kernel 2) (δ : ℝ) (u : Leg) :
    Same (Grade.law H δ) (token ℝ (s.post N i u))
      ((σ₀/j.a.val)^δ • token ℝ (Mixed.leg (s.normal N i) Atlas.north
        (s.localAt N i u.1, ρ * (j.a * u.2.1), u.2.2))) := by
  let a := Mixed.scale (s.normal N i) Atlas.north (s.localAt N i u.1)
  let r := a * (ρ * (j.a * u.2.1))
  have he : (s.post N i u).2.1.val / r.val = σ₀ / j.a.val := by
    change a.val * ((s.pitch N windowRadius).val * u.2.1.val) /
      (a.val * ((ρ).val * (j.a.val * u.2.1.val))) = _
    rw [mul_div_mul_left _ _ a.property.ne',← pitch s N hscale g l,mul_assoc,
      mul_div_mul_left _ _ (ρ).property.ne',mul_div_mul_right _ _ u.2.1.property.ne']
  have ht := law_single H δ (s.post N i u) r
  rw [he] at ht
  exact ht

theorem deck (H : Kernel 2) (δ : ℝ) :
    Same (Grade.law H δ) (s.deck N i w.val)
      ((((σ₀/j.a.val)^δ)^w.val.1) • word ℝ ((mountedGraph j g l x₀ w).place Atlas.north)) := by
  rw [graph j s N hscale g l i w]
  have ht := Same.product (a := univ) (fun r _ => pin j s N hscale g l i H δ (w.val.2 r).pin)
  rw [prod_const,card_univ,Fintype.card_fin] at ht
  exact ht

theorem plain : Plain (mountedGraph j g l x₀ w).word := by
  rw [graph j s N hscale g l i w]
  exact fun _ => rfl

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
