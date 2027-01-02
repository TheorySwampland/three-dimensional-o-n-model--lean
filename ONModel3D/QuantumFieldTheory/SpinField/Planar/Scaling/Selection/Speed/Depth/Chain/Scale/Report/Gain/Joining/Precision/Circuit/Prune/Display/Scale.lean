module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Reprice

/-! Restore the actual chart coordinates of each surviving diagram from its original site and number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act compose)
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (act_compose)
open Report (tile tile_zero)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Circuit.Action (Port moved)
open Exterior (Reading)
open scoped Classical

variable {κ ι α : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) {η θ : Wide}
    {D : ι → Route} {G : Finset ι}
local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1200000

def step (m k : ℕ) : Spacing :=
  ⟨((width m:ℝ)⁻¹)^k,pow_pos (inv_pos.mpr (Register.width_real m)) k⟩

def spacing (k : ℕ) : Spacing :=
  ⟨r * (step m k).val,mul_pos g.geometry.step (step m k).property⟩

def frame (i : Site) (k : ℕ) : Sphere :=
  ((spacing g k).val • embed i,spacing g k)

theorem step_succ (F : Frame κ) (m k : ℕ) :
    compose (0,tile F m 0) (0,step m k) = (0,step m (k+1)) := by
  refine Prod.ext (by simp [compose]) (Subtype.ext ?_)
  change (tile F m 0).val * ((width m:ℝ)⁻¹)^k = ((width m:ℝ)⁻¹)^(k+1)
  rw [tile_zero,pow_succ']

theorem iterated (F : Frame κ) (m k : ℕ) :
    (moved F m)^[k] = act (0,step m k) := by
  induction k with
  | zero =>
    have h : step m 0 = ⟨1,one_pos⟩ := Subtype.ext (pow_zero _)
    rw [h,Exterior.act_identity,Function.iterate_zero]
  | succ k ih =>
    rw [Function.iterate_succ',ih]
    funext x
    rw [Function.comp_apply,Action.moved,act_compose,step_succ]

theorem scaled (i : Site) (k : ℕ) :
    compose (0,step m k) (r • embed i,⟨r,g.geometry.step⟩) = frame g i k := by
  have h : (step m k).val * r = (spacing g k).val := mul_comm _ _
  refine Prod.ext ?_ (Subtype.ext h)
  change 0 + (step m k).val • r • embed i = (spacing g k).val • embed i
  rw [zero_add,smul_smul,h]

theorem letter (i : Site) (k : ℕ) (x : Slot.Local F u) :
    spot g ⟨.letter i,k⟩ x = (nodes x.val).image (act (frame g i k)) := by
  change (nodes (Placement.place (r • embed i) ⟨r,g.geometry.step⟩ x.val)).image
    ((moved F m)^[k]) = _
  rw [iterated,Initial.Place.nodes (r • embed i,⟨r,g.geometry.step⟩),image_image]
  refine congrArg (fun f => (nodes x.val).image f) (funext fun z => ?_)
  rw [Function.comp_apply,act_compose,scaled]

theorem group (X : Finset Site) (k : ℕ) (x : Fiber F (v₀) r X) :
    spot g ⟨.group X,k⟩ x = (nodes x.val).image (act (0,step m k)) := by
  rw [← iterated F]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end
