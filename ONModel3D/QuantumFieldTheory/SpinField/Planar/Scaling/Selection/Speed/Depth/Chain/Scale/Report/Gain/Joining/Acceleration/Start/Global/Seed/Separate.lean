module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Affine

/-! Single-cell affinity survives the full Taylor history and the substitution of the measured singleton representative. -/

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
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : Cell n → Kernel (Cell n) Unit M n}
    (h : Bound a θ (Fintype.card (Cell n)) B (menu L))
    (g : Rule a θ B L) (hd : Natural a θ (menu L))
    (ha : M.loss ≤ a.val)
    (v : (Cell n → U) → ℕ → N (Surface.State (Cell n) Unit M n)) (α : ℝ)
    (A : Finset (Cell n)) (p : (Cell n → U) → Cell n → N Graph)
    (hv : ∀ l, Separate (fun x => v x l))
    (ht : |α| * Bound.rate B a θ < 1)
    (hp : ∀ x, Bound.polynomial (v x))
    (hg : ∀ i, Separate (fun x => p x i))

include hv

theorem history_separate (m l k j : ℕ) :
    Separate (fun x => h.history (v x) m l k j) := by
  induction k generalizing j with
  | zero =>
    by_cases hj : j = 0
    · simp only [hj,Bound.history_zero]
      exact hv _
    simp only [Bound.history,ite_eq_right hj]
    exact Affine.const _
  | succ k ih =>
    simp only [Bound.history,Precision.Shuffle.advance,Precision.Shuffle.splitAt]
    exact Affine.add (Affine.smul _ (Affine.apply _ (ih _)))
      (Affine.sum _ fun _ _ => Affine.apply _ (ih _))

theorem reverse_separate (m : ℕ) : Separate (fun x => h.reverse (v x) α m) := by
  simp only [Bound.reverse,coefficient,Precision.Shuffle.final,splitAt,Precision.Shuffle.evaluate]
  refine Affine.sum _ fun l _ => Affine.smul _ (Affine.sum _ fun k _ => ?_)
  exact Affine.smul _ (Affine.map _ (history_separate h v hv m l k _))

include ht hp

theorem portion_separate : Separate (fun x => portionAt ha h α A (v x)) :=
  Affine.apply (strip ha A) (Affine.series (reverse_separate h v α hv)
    (fun x => (h.polynomial_absolute (v x) α (hp x) ht).of_norm.hasSum))

include hg in
theorem piece_separate : Separate (fun x => piece ha h α A (v x) (p x)) := by
  by_cases hA : ∃ i, A = {i}
  · simp only [piece,dite_eq_left hA]
    exact Affine.add (hg hA.choose) (Affine.sub (portion_separate h ha v α A hv ht hp)
      (portion_separate h ha v 0 A hv (by simp) hp))
  simp only [piece,dite_eq_right hA]
  exact portion_separate h ha v α A hv ht hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
