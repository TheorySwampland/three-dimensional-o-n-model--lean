module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Grid

/-! Both physical tests for a pressure step reduce to real
graph identities for the very same local choice of registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum Network.Flow
open Spherical.Pressure
open Spherical.Pressure.Geometry (Anchor)
open Spherical.Pressure.Grid (Body canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

local notation "Common₀" => Spherical.Projection.Carrier.Common

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Grid.Record (n*b) ha (Common₀ E)) (y : Grid.Record n ha (Common₀ E))
    {w : Cost.Stage M E U n b ha c D B} (a : Bool → Anchor (n*b))
    (q : Grid.Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common₀ E) (Common₀ E) k b p c D H)
    (he : x.Even m)
    {v : Body (n*b) ha (Common₀ E)}
    {T : Type} [CommRing T] [Algebra ℝ T] (z : Grid.Letters (n*b) (Common₀ E) → T)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable [CompleteSpace E] (φ : T →ₗ[ℝ] ℝ)
    (hx : ∀ s, x.read s = (φ (s.map z).prod : ℂ))

local notation "l₀" => q.paired x y a m he
local notation "r₀" => Grid.Draw.registration x y w a

include hx in
theorem grid_exchange (hv : ‖v‖ ≤ R+R)
    (hr : Exchanges (blocks (l₀).proximity)
      (Translation.Vacuum.next (l₀).proximity x.layer.G x.layer.S)
      (component x.layer.G x.layer.S ((l₀).scalar.a v) (first x.board z v))
      ((r₀).original (placed x y a q m he v z)) φ) :
    Fusion.Exchange (blocks (l₀).proximity)
      (Translation.Vacuum.next (l₀).proximity x.layer.G x.layer.S)
      (Translation.Vacuum.activity x.layer.G (l₀).scalar.rank x.layer.S
        (fun i => ((l₀).scalar.a v i:ℂ)) (x.layer.graph v))
      ((l₀).r.original ((l₀).label ((l₀).scalar.ι v))) x.layer.read :=
  board_exchange x.board z φ hx (r₀) (packet_at x y a q m he hv) v
    ((l₀).scalar.at_real hv) (l₀).scalar.separate hr

include hx in
theorem grid_decode (hv : ‖v‖ ≤ R+R)
    {T' : Type} [CommRing T'] [Algebra ℝ T'] (z' : Grid.Letters n (Common₀ E) → T')
    (ψ : T' →ₗ[ℝ] ℝ) (hy : ∀ s, y.read s = (ψ (s.map z').prod : ℂ))
    (t : Finset (Finset (Spherical.Atlas.Cell n)))
    (hr : φ (∏ i ∈ t, (r₀).result (placed x y a q m he v z) i) =
      ψ (∏ i ∈ t, first y.board z' ((l₀).transfer v) i)) :
    x.layer.read (∏ i ∈ t, (l₀).r.result ((l₀).label ((l₀).scalar.ι v)) i) =
      y.layer.read (∏ i ∈ t, y.layer.graph ((l₀).transfer v) i) :=
  board_decode (Y := Spherical.Atlas.Cell n)
    x.board z φ hx (r₀) (packet_at x y a q m he hv)
    y.board z' ψ hy ((l₀).transfer v) t hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
