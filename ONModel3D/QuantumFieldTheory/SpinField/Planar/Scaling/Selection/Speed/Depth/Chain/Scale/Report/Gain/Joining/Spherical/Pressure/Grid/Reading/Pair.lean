module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separated exteriors and the chosen point share one valid chart after
pooling. Its center bounds leave half the parent radius unused. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b m d : ℕ} {g O : Graph}
    {x : Cell (n*b)} {t : Finset (Cell (n*b))}

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
local notation "r₀" => (1/(m:ℝ))

set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000

def Far (M : Model F) (n : ℕ) (x : Cell (n*b)) (t : Finset (Cell (n*b))) : Prop :=
  ∀ y ∈ t, 2*(M.radius*((1/(n:ℝ))/2)) < dist x.center y.center

theorem remote (hs : M.radius * (ρ/2) ≤ 1)
    (hO : near M n t O) (hf : Far M n x t) :
    Unroll.Remote M n x.center O := by
  refine ⟨⟨hO.2.1,hO.2.2.1,fun i => (Mixed.Pocket.radius_bound hO i).trans hs⟩,?_⟩
  intro i
  obtain ⟨y,hy,h⟩ := hO.2.2.2.2 i
  have ht := dist_triangle x.center (O.point i) y.center
  rw [dist_comm x.center (O.point i)] at ht
  linarith only [hf y hy,h,ht]

theorem tight (h : Unroll.Tight M n x.center g) :
    near M n {x} g := by
  refine Model.recenter h fun _ _ => ⟨x,mem_singleton_self _,?_⟩
  rw [dist_self,zero_add]

theorem paired (hg : near M n {x} g) (hO : near M n t O)
    (hf : Far M n x t) : near M n (insert x t) (Patch.union g O) := by
  let i : Bool → Finset (Cell (n*b)) := fun j => if j then t else {x}
  have h (j : Bool) : near M n (i j) (Patch.pair g O j) := by
    cases j
    · exact hg
    exact hO
  refine Model.combine h ?_ ?_
  · intro j k hj u hu v hv
    cases j <;> cases k
    · exact (hj rfl).elim
    · rw [mem_singleton.mp (show u ∈ ({x} : Finset _) from hu)]
      exact hf v hv
    · rw [mem_singleton.mp (show v ∈ ({x} : Finset _) from hv),dist_comm]
      exact hf u hu
    exact (hj rfl).elim
  intro j
  cases j
  · exact singleton_subset_iff.mpr (mem_insert_self _ _)
  exact subset_insert _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
