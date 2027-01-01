module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Inject
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Parent

/-! The physical state on one mesh has a compatibility condition at every live support.
This condition is preserved under finite sums of supported packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical

variable {n : ℕ} {A : ℝ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def supported (ha : 0 ≤ A) (U : Finset (Cell n) → Submodule ℝ G) :
    Submodule ℝ (Body n ha G) where
  carrier := {v | ∀ i ∈ active n A ha, Record.coordinate i v ∈ U i}
  add_mem' := by
    intro v w hv hw i hi
    rw [map_add]
    exact (U i).add_mem (hv i hi) (hw i hi)
  zero_mem' := by
    intro i _
    rw [map_zero]
    exact (U i).zero_mem
  smul_mem' := by
    intro a v hv i hi
    rw [map_smul]
    exact (U i).smul_mem a (hv i hi)

theorem put_supported (ha : 0 ≤ A) (U : Finset (Cell n) → Submodule ℝ G)
    {i : Finset (Cell n)} {v : G} (h : v ∈ U i) :
    put ha i v ∈ supported ha U := by
  intro j hj
  change (canvas n ha).atSet ℝ (fun _ => G) j ((canvas n ha).inject ℝ (fun _ => G) i v) ∈ U j
  by_cases he : j = i
  · subst j
    rw [Canvas.at_inject _ _ _ i hj]
    exact h
  rw [Canvas.at_other _ _ _ he]
  exact (U j).zero_mem

open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {b : ℕ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable (U₁ : Finset (Cell (n*b)) → Submodule ℝ (Common E))
    (U₀ : Finset (Cell n) → Submodule ℝ (Common E))
    (hpack : w.Packets U₀)
    (hpoint : ∀ i : Cell (n*b), ∀ z ∈ U₁ {i},
      w.point i (centered m {i} z) ∈ U₀ {Cell.parent w.positive i})

include hpack hpoint in
theorem assigned_mem {v : Body (n*b) ha (Common E)} (hv : v ∈ supported ha U₁)
    {j : Cluster (n*b)} (hj : j ∈ Draw.domain n b ha) :
    q.assigned x y a m he v j ∈ U₀ (Draw.site a w.positive j) := by
  by_cases hd : admitted x.layer.G x.layer.S (Draw.payload j)
  · rw [q.assigned_live x y a m he v j hd,direct,dite_eq_left (Draw.member.mp hj)]
    refine (U₀ _).smul_mem _ ?_
    refine (Draw.stage w a (Draw.side j)).parent U₀ hpack (Draw.member.mp hj)
      (fun i => (x.axis m he).image v i.val) fun i _ => ?_
    exact hpoint i _ (hv {i} ((canvas (n*b) ha).point i))
  rw [q.assigned_dead x y a m he v j hd]
  exact (U₀ _).zero_mem

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
