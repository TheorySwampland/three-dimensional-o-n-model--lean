module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Transition

/-! Evaluate the two-way registration on the same real graph coordinates.
The choice changes only the destination of a component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Acceleration.Scalar
open Spherical.Projection (Canvas)
open Spherical.Projection.Carrier
open scoped Classical

variable {X G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {b p c D H : ℝ}

open Reference Translation.Vacuum
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Layer V}
    [Fintype g.X] {u : Canvas g.X} {m : Gauge u G E k b p c D H}
    {O : g.X → Finset g.X} {R C L : ℝ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F₀ : Gas g.Item}
    {r : Fusion.Registration (blocks F₀) (Translation.Vacuum.next F₀ g.G g.S) h.H h.S J}
    {B e : ℝ} {s : r.Sizing id (Geometry.rate k) (D*(5*R)) B}

namespace Axis
variable (q : Axis g m O) (t : Space.Vacuum.Parameters (g := g) O D R C L)
    (f : Process s E c e) (hc : (H + D) * (5*R) ≤ s.C)

theorem admitted_value (x : V) (j : J) (hj : admitted g.G g.S (r.label j)) :
    q.value f x j = f.run j (fun i => q.image x i.val) :=
  ite_eq_left hj

theorem rejected_value (x : V) (j : J) (hj : ¬ admitted g.G g.S (r.label j)) :
    q.value f x j = 0 :=
  ite_eq_right hj

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 255000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

-- Comparing the functions must not enumerate the finite grid.
attribute [local irreducible] direct Geometry.source

theorem split_function :
    (q.split x y a).run = fun j z =>
      (2:ℝ)⁻¹ • direct (Draw.stage w a (Draw.side j)) (Draw.payload j) z := by
  unfold split
  rfl

theorem assigned_live (v : Body (n*b) ha (Common E)) (j : Cluster (n*b))
    (hj : admitted x.layer.G x.layer.S (Draw.payload j)) :
    q.assigned x y a m he v j =
      (2:ℝ)⁻¹ • direct (Draw.stage w a (Draw.side j)) (Draw.payload j)
        (fun i => (x.axis m he).image v i.val) := by
  have h : admitted x.layer.G x.layer.S ((Draw.registration x y w a).label j) := hj
  have h₀ := (x.axis m he).admitted_value (q.split x y a) v j h
  rw [q.split_function] at h₀
  exact h₀

theorem assigned_dead (v : Body (n*b) ha (Common E)) (j : Cluster (n*b))
    (hj : ¬ admitted x.layer.G x.layer.S (Draw.payload j)) :
    q.assigned x y a m he v j = 0 :=
  (x.axis m he).rejected_value (q.split x y a) v j hj

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
