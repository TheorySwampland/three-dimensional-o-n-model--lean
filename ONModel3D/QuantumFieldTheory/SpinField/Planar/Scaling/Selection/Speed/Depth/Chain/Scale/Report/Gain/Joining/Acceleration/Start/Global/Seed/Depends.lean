module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Projection

/-! For a fixed support the projected response only sees the source columns supported in that set. -/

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
open Precision.Shuffle (advance splitAt coefficient)
variable {U : Type}
    {L : Cell n → Kernel (Cell n) Unit M n}
    (h : Bound a θ (Fintype.card (Cell n)) B (menu L))
    (g : Rule a θ B L) (hd : Natural a θ (menu L))
    (ha : M.loss ≤ a.val)
    (v : (Cell n → U) → ℕ → N (Surface.State (Cell n) Unit M n)) (α : ℝ)
    (A : Finset (Cell n)) (p : (Cell n → U) → Cell n → N Graph)
    (ht : |α| * Bound.rate B a θ < 1)
    (hp : ∀ x, Bound.polynomial (v x))

variable (hu : ∀ l, Depends A (fun x => gate A (v x l)))
    (hq : ∀ i, Depends {i} (fun x => p x i))

include g hd ht hp hu

theorem portion_depends : Depends A (fun x => portionAt ha h α A (v x)) := by
  intro x y hxy
  have he : (fun l => gate A (v x l)) = fun l => gate A (v y l) :=
    funext fun l => hu l x y hxy
  let h₁ := h.restricted A (g.local_cost h.one A)
  have hk (m : ℕ) : strip ha A (h.reverse (v x) α m) =
      strip ha A (h.reverse (v y) α m) := by
    simp only [strip,ContinuousLinearMap.comp_apply,h.projected A h₁ (g.outside A) _ _ hd,he]
  have hs (x) : HasSum (fun m => strip ha A (h.reverse (v x) α m))
      (portionAt ha h α A (v x)) :=
    (h.polynomial_absolute (v x) α (hp x) ht).of_norm.hasSum.mapL _
  exact (hs x).unique ((hs y).congr_fun hk)

include hq in
theorem piece_depends : Depends A (fun x => piece ha h α A (v x) (p x)) := by
  intro x y hxy
  have hh := portion_depends h g hd ha v α A ht hp hu x y hxy
  by_cases hA : ∃ i, A = {i}
  · have he := portion_depends h g hd ha v 0 A (by simp) hp hu x y hxy
    have h₁ := hq hA.choose x y (by rw [← hA.choose_spec]; exact hxy)
    simp only [piece,dite_eq_left hA,hh,he,h₁]
  simp only [piece,dite_eq_right hA,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
