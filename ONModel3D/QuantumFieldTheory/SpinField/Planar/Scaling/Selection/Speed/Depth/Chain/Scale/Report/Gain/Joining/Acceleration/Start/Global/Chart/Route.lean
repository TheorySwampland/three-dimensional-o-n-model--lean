module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Atom

/-! Pass deposited chart rows to the physical convolution algebra. Tests of the terminal projection, including multiplication by a spectator, pull back to a bounded test on each original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Spherical.Pressure.Convolution
  (Space Symmetric inventory read project atom_eq project_eq project_product
    inventory_union lift lift_raw_eq lift_tested combine_raw read_project)
open Spherical.Pressure.Convolution.Raw.Surface (erase_pulls erase_raw)
open Spherical.Pressure.Grid.Reading (step_pos)
open Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start.Global.Seed (scalar)

variable (hθ : M.loss ≤ θ.val) (hn : 0 < n) (r : ℝ)
    (T : Table.Map Graph) (ht : Symmetric M r T) (v : Space M r)

def route : N V →ₗ[ℝ] Space M r :=
  (lift M (step_pos hn) r).comp (((erase M n θ hθ).comp (tag plain)).toLinearMap)

theorem route_eq (x : N V) :
    route hθ hn r x = lift M (step_pos hn) r (untag hθ x) := rfl

theorem route_atom (x : V) :
    route hθ hn r (priceAt M n θ x • N.dirac x) = scalar M r x.val := by
  rw [route_eq,untag,tag,map_smul,N.reindex_dirac]
  change lift M (step_pos hn) r (erase M n θ hθ
    (Surface.charge θ (plain,x) • N.dirac (plain,x))) = _
  rw [erase_raw,lift_raw_eq]
  rfl

theorem route_test :
    Tested (fun x => read M r T ht (route hθ hn r x * v)) := by
  obtain ⟨f,hf⟩ := lift_tested M (step_pos hn) r T ht v
  obtain ⟨g,hg⟩ := erase_pulls (I := Unit) (Z := Unit) (n := n) hθ f
  exact ⟨N.pre (Prod.mk plain) (measurable_const.prodMk measurable_id) g,
    fun x => (hf _).trans ((hg _).trans (N.eval_reindex ..))⟩

theorem read_ext {a b : Space M r}
    (he : ∀ T : Table.Map Graph, ∀ ht : Symmetric M r T, read M r T ht a = read M r T ht b) :
    a = b := by
  obtain ⟨x,rfl⟩ := Pressure.Convolution.surjective M r a
  obtain ⟨y,rfl⟩ := Pressure.Convolution.surjective M r b
  exact (project_eq M r).mpr he

theorem scalar_join (M : Model F) (r : ℝ) {x y z : Graph}
    (he : inventory z = inventory x + inventory y) :
    scalar M r z = scalar M r x * scalar M r y := by
  have hh := atom_eq M r (he.trans (inventory_union x y).symm)
  rw [← combine_raw M r x y,project_product] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
