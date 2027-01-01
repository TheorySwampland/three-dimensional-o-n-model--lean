module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Grid

/-! The real labels of the two-choice transition are the retained
labels in both copies. A coordinate identity in the common graph
algebra therefore decodes every pair of remaining families. -/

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
    {c D B p δ R Z H L C : ℝ} {k j K : ℕ}
    (x : Grid.Record (n*b) ha (Common₀ E)) (y : Grid.Record n ha (Common₀ E))
    {w : Cost.Stage M E U n b ha c D B} (a : Bool → Anchor (n*b))
    (q : Grid.Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common₀ E) (Common₀ E) k b p c D H)
    (he : x.Even m)
    {v : Body (n*b) ha (Common₀ E)}
    {T : Type} [CommRing T] [Algebra ℝ T] (z : Grid.Letters (n*b) (Common₀ E) → T)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable [CompleteSpace E] {θ ρ s : ℝ} (hK : Uniform b A K) (ht : θ ∈ Set.Ioc (0:ℝ) 1)
    (hρ : ρ^2 ≤ 1/4) (hs : 0 ≤ s) (hr : s ≤ 5*R*θ)
    (hv : ‖v‖ ≤ (ρ^2)^j*s) (hv' : ‖v‖ ≤ R+R)

local notation "s₀" => grid x y a q m he hK ht hρ hs hr hv
local notation "l₀" => q.paired x y a m he
local notation "r₀" => Grid.Draw.registration x y w a
local notation "p₀" => placed x y a q m he v z

include hv'

theorem retained_label (i) (hi : i ∈ (s₀).stage.r.domain) :
    Interpret z (output (l₀) v i) ((p₀) i) :=
  on_label x.board z (r₀) (packet_at x y a q m he hv') i hi

theorem grid_advance (φ : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (z' : Grid.Letters n (Common₀ E) → T)
    (hy : ∀ i ∈ y.layer.S, (r₀).result (p₀) i = first y.board z' ((l₀).transfer v) i)
    (D₁ D₂ : Portion x.layer) (e : (s₀).stage.Choice D₁.roots)
    (f : (s₀).stage.Choice D₂.roots) (u t : T) :
    (s₀).Decode D₁ D₂ (coupled x.board z (load φ u t)) e f ((l₀).transfer v)
      (coupled y.board z' (load φ
        (u*carry x.board y.board z (s₀) D₁ (p₀) e)
        (t*carry x.board y.board z (s₀) D₂ (p₀) f))) :=
  advance φ x.board y.board z z' (s₀) hy
    (retained_label x y a q m he z hK ht hρ hs hr hv hv') hv' D₁ D₂ e f u t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
