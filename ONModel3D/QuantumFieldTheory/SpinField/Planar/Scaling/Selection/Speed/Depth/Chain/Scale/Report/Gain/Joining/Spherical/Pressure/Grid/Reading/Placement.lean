module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Dispatch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Lone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Localized

/-! Only a single occupied cell may change its algebra class. Each branch
separately retains support near the original child cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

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
    (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E)) (y : Record n ha (Spherical.Projection.Carrier.Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

open Pressure.Convolution (Carried lift)
open Spherical.Projection.Registration (vacuum)


attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable {u : Cluster (n*b)} (r : ℝ)

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
local notation "ε" => (step_pos (Nat.mul_pos w.width w.positive))
local notation "λ₀" => (step_pos w.width)
variable (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E)

local notation "G₀" => blocks (contact (n*b) A ha)
local notation "S₀" => active (n*b) A ha

def placed (w : Stage M E U n b ha c D B)
    (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E) (u : Cluster (n*b)) :=
  if admitted (G₀) (S₀) u then Terms.direct w u (fun i => z i.val) else 0

def before (w : Stage M E U n b ha c D B) (r : ℝ)
    (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E) :=
  Translation.Vacuum.part (G₀) (S₀) fun j => lift M (step_pos (Nat.mul_pos w.width w.positive)) r (total (z j))

variable (hz : ∀ j ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha),
      Carried (M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (Cost.visible j)) (total (z j)))

include hz in
theorem unchanged (hu : u ∈ source n b A ha) (h : ∀ i : Cell (n*b), u ≠ {.inl {i}}) :
    Carried (near M n (unionChild u)) (total (placed w z u)) ∧
      lift M λ₀ r (total (placed w z u)) = before w r z u := by
  by_cases hd : admitted (G₀) (S₀) u
  · rw [placed,ite_eq_left hd,Terms.direct,dite_eq_left hu,before,part,ite_eq_left hd]
    exact nonpoint w r hu hd h z (fun _ hj => hz _ (hd.subset hj))
  rw [placed,ite_eq_right hd,before,part,ite_eq_right hd,map_zero,map_zero]
  exact ⟨Carried.zero _,rfl⟩

include x

theorem point_admitted (i : Cell (n*b)) : admitted (G₀) (S₀) {.inl {i}} :=
  Cost.Axis.accepted (g := x.layer) (i := {i}) ((canvas (n*b) ha).point i)

theorem placed_one (i : Cell (n*b)) :
    placed w z {.inl {i}} = w.point i (z (.inl {i})) := by
  have hi : ({i} : Finset (Cell (n*b))) ∈ active (n*b) A ha := (canvas (n*b) ha).point i
  rw [placed,ite_eq_left (point_admitted x i),Terms.direct,dite_eq_left (Terms.lone hi),
    w.dispatch_single,w.point_eq]

theorem before_one (i : Cell (n*b)) :
    before w r z {.inl {i}} = lift M ε r (total (z (.inl {i}))) := by
  rw [before,part,ite_eq_left (point_admitted x i),prod_singleton]

include hz in
theorem located (hp : ∀ i : Cell (n*b), Carried (near M n {i})
    (total (w.point i (z (.inl {i}))))) (hu : u ∈ source n b A ha) :
    Carried (near M n (unionChild u)) (total (placed w z u)) := by
  by_cases he : ∃ i : Cell (n*b), u = {.inl {i}}
  · obtain ⟨i,rfl⟩ := he
    rw [child_singleton,placed_one x]
    exact hp i
  exact (unchanged w 0 z hz hu (not_exists.mp he)).1

include hz in
theorem before_near (hu : u ∈ source n b A ha) :
    Convolution.Localized M r (near M n (unionChild u)) (before w r z u) := by
  by_cases he : ∃ i : Cell (n*b), u = {.inl {i}}
  · obtain ⟨i,rfl⟩ := he
    rw [child_singleton,before_one x]
    have hv : Carried (M.Valid Cell.center σ {i}) (total (z (.inl {i}))) :=
      hz _ (inl_mem_disjSum.mpr ((canvas (n*b) ha).point i))
    exact (hv.localized M ε r).mono fun _ hg => tighter w.width w.scale hg
  obtain ⟨h',h₀⟩ := unchanged w r z hz hu (not_exists.mp he)
  rw [← h₀]
  exact h'.localized M λ₀ r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
