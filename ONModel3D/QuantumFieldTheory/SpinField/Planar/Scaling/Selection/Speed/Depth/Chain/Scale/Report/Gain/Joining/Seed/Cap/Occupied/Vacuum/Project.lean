module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Board

/-! A graph read at its true cell image gives the same full sum on the pressure board, with no separation assumption between sites inside a cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network.Flow
open Spherical
open Spherical.Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Coupling (compatible)
open Spherical.Mixed (Graph)
open Spherical.Pressure
open Spherical.Pressure.Geometry (active)
open Spherical.Pressure.Convolution (Carried lift)
open Spherical.Pressure.Grid.Actual (enter enter_mem enter_read enter_bound)
open Letter.Period.Magnetic (N)
open Slot (Mass)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u r : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
    {I : Type} (ι : I → Cell n) (V : Finset I) (g : Finset I → N Graph)

local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Spherical.Projection.Price.weight b p (4*k)
local notation "G₀" => Grid.Record.coordinate
local notation "θ" => (1/(n:ℝ))

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

local notation "f₀" => grouped ι V g
local notation "U₀" => entry S P ha b p k (f₀)
variable {hn : 0 < n}
local notation "L₀" => lift M (Grid.Reading.step_pos hn) r

theorem grouped_carried
    (hg : ∀ X ⊆ V, Carried (M.Valid Cell.center θ (X.image ι)) (g X))
    (i : Finset (Cell n)) : Carried (M.Valid Cell.center θ i) ((f₀) i) := by
  intro T hT
  rw [grouped,map_sum,_root_.sum_apply]
  refine sum_eq_zero fun X hx => ?_
  obtain ⟨hx,he⟩ := (splits_iff ι).mp hx
  exact hg X hx T (by rw [he]; exact hT)

theorem grouped_legal {a δ : ℝ} {η : Wide} {ρ : Critical.Spacing}
    (hg : ∀ X ⊆ V, Carried (M.Valid Cell.center θ (X.image ι)) (g X))
    (hi : i ∈ active n A ha) :
    G₀ i (U₀) ∈ compatible M a δ η ρ S P i :=
  legal S P ha b p k (f₀) hi (grouped_carried ι V g hg i)

theorem grouped_lift (M : Model F) (hn : 0 < n) (r : ℝ) (i : Finset (Cell n)) :
    lift M (Grid.Reading.step_pos hn) r ((f₀) i) =
      grouped ι V (fun X => lift M (Grid.Reading.step_pos hn) r (g X)) i := by
  rw [grouped,grouped,map_sum]

theorem board_sum [DecidableEq I] {φ : Convolution.Space M r →ₗ[ℝ] ℝ} {D : ℝ}
    {x : Grid.Record n ha (W)} {hb : 0 < b}
    (h : Grid.Reading.Measures x hb p D k φ)
    (h₀ : (L₀) (g ∅) = 1)
    (hm : ∀ X ⊆ V, ∀ Y ⊆ V, Disjoint X Y → (L₀) (g (X ∪ Y)) = (L₀) (g X) * (L₀) (g Y)) :
    x.layer.Z (U₀) = ∑ X ∈ V.powerset, φ ((L₀) (g X)) := by
  have hzero : (L₀) ((f₀) ∅) = 1 := by rw [grouped_empty,h₀]
  refine (decoded (hn := hn) S P ha b p k (f₀) h hzero ?_).trans ?_
  · intro v w hvw
    rw [grouped_lift ι V g M hn r (v ∪ w),grouped_lift ι V g M hn r v,grouped_lift ι V g M hn r w]
    exact grouped_product ι (fun X => (L₀) (g X)) hvw.disjoint hm
  simp only [← map_sum,grouped_total]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
