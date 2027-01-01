module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Column

/-! Data shared by the physical pressure map and its two linearized sectors.
The scalar gauge only reads the one-cell coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
structure Step (M : Model F) (E U : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (n b : ℕ) (ha : 0 ≤ A) (k : ℕ)
    (c D B p δ R Z H L C : ℝ) where
  x : Record (n*b) ha (Common E)
  y : Record n ha (Common E)
  w : Stage M E U n b ha c D B
  a : Bool → Anchor (n*b)
  q : Terms w k p δ R Z H L C
  m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H
  he : x.Even m
  take : ∀ i, m.take i = 1
  blind : ∀ i, (∀ u : Cell (n*b), i ≠ {u}) → m.read i = 0

namespace Step

variable [CompleteSpace E] (s : Step M E U n b ha k c D B p δ R Z H L C)

abbrev combine := s.q.paired s.x s.y s.a s.m s.he

abbrev derivative := s.combine.derivative 0

theorem point (i : Cell (n*b)) (z : Common E) :
    s.derivative (put ha {i} z) =
      put ha {Cell.parent s.w.positive i} (s.w.point i (z - s.m.read {i} z • s.m.empty)) := by
  refine (s.q.paired_one s.x s.y s.a s.m s.he i z).trans ?_
  rw [s.take]
  rfl

theorem column {γ : ℝ} (hp : M.exponent + γ ≤ p)
    (hex : (b:ℝ)^(M.exponent+γ) * Real.exp (-(1/8*(b:ℝ))) ≤ 1)
    {i : Finset (Cell (n*b))} (hi : i ∈ active (n*b) A ha)
    (hm : ∀ u : Cell (n*b), i ≠ {u}) (z : Common E) :
    Canvas.Column s.derivative (Spherical.Projection.around n b 2)
      (2*D*Real.exp δ*(b:ℝ)^(-γ)) i z :=
  s.q.paired_many s.x s.y s.a s.m s.he hp hex (s.take i) (s.blind i hm) hi hm z

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
