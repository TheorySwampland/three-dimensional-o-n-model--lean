module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Affine

/-! A multilinear assembly of columns indexed by distinct cells is affine in each separate field variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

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
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}
local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "L₀" => Kernel (Cell n) Unit M n
local notation "σ" => 1/(n:ℝ)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

open Pressure.Grid.Local (Separate Depends)

variable {U V R : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f g : (Cell n → U) → V}
namespace Affine

open Function (update)

theorem multilinear {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι → Y) (he : Function.Injective e)
    (P : ContinuousMultilinearMap ℝ (fun _ : ι => V) R)
    (L : ι → U →L[ℝ] V) :
    Separate (fun x : Y → U => P (fun i => L i (x (e i)))) := by
  intro x a v r
  dsimp only
  let y := fun i => L i (x (e i))
  by_cases h : ∃ i, e i = a
  · obtain ⟨i,rfl⟩ := h
    have hu (c : ℝ) : (fun j => L j ((x+c • (Pi.single (e i) v : Y → U)) (e j))) =
        update y i (y i + c • L i v) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [y]
      simp [Function.update_of_ne hj,Pi.single_eq_of_ne (he.ne hj),y]
    have hv := hu 1
    rw [one_smul,one_smul] at hv
    rw [hu,hv,P.map_update_add,P.map_update_add,P.map_update_smul,Function.update_eq_self]
    change P y + r • P _ = P y + r • (P y + P _ - P y)
    rw [add_sub_cancel_left]
  have hu (c : ℝ) : (fun j => L j ((x+c • (Pi.single a v : Y → U)) (e j))) = y := by
    funext j
    have hj : e j ≠ a := fun h' => h ⟨j,h'⟩
    simp [Pi.single_eq_of_ne hj,y]
  have hv := hu 1
  rw [one_smul] at hv
  rw [hu,hv]
  change P y = P y + r • (P y - P y)
  rw [sub_self,smul_zero,add_zero]

end Affine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
