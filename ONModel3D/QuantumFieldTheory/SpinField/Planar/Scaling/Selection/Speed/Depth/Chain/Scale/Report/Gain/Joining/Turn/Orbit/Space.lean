module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Cell

/-! The low field rotates together with its spatial address. The same action commutes with taking the parent of a site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Slot (Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Calibration.Symmetry
open Support (Space Fiber)
open Acceleration.Bundle (Activity Sheet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X Y : Finset Site}
    {η θ : Wide} {g : Group3}

open Network.Eliminate (low bandTurn)
open Stress.Fixed.Construction.Mesh.Root
open Critical
variable {Q : FieldLaw 2} {Δ : ℝ} (sp : Spectrum Q Δ) (p : ℝ)
local notation "U" => low Q Δ p
local notation "τ" => bandTurn sp.system sp.orthogonal

def covariantInput : AddSubgroup (Sheet Site U) where
  carrier := {v | ∀ (g : Group3) x, v (site g.1 x) = τ g (v x)}
  zero_mem' := by
    intro g x
    exact (map_zero (τ g : U →L[ℝ] U)).symm
  add_mem' := by
    intro v w hv hw g x
    change v (site g.1 x) + w (site g.1 x) = τ g (v x + w x)
    rw [map_add,hv g x,hw g x]
  neg_mem' := by
    intro v hv g x
    change -(v (site g.1 x)) = τ g (-(v x))
    rw [map_neg,hv g x]

theorem covariantInput_closed : IsClosed (covariantInput sp p : Set (Sheet Site U)) := by
  change IsClosed {v : Sheet Site U | ∀ (g : Group3) x, v (site g.1 x) = τ g (v x)}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun g => isClosed_iInter fun x => ?_
  exact isClosed_eq (Bundle.get (fun _ : Site => U) (site g.1 x)).continuous
    ((τ g : U →L[ℝ] U).continuous.comp (Bundle.get (fun _ : Site => U) x).continuous)

theorem input_parent (m : ℕ) (R : U →L[ℝ] U)
    (hr : ∀ g x, R (τ g x) = τ g (R x)) {v : Sheet Site U}
    (hv : v ∈ covariantInput sp p) :
    Bundle.repeatAlong (Bundle.lattice m).parent R v ∈ covariantInput sp p := by
  intro g i
  change R (v (Block.index 0 m (site g.1 i))) = τ g (R (v (Block.index 0 m i)))
  rw [Draw.site_index,hv g,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
