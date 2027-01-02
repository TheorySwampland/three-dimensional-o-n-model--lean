module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Polynomial

/-! Use the measured single-cell column as representative of the initial term. The real response retains the exact registered support. -/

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

variable (ha : M.loss ≤ a.val) {L : Cell n → Kernel (Cell n) Unit M n} (h : Bound a θ (Fintype.card (Cell n)) B (menu L))
    (α : ℝ) (A : Finset (Cell n)) (x : ℕ → N (Surface.State (Cell n) Unit M n))

def strip : N W →L[ℝ] N Graph :=
  (erase M n a ha).comp (slice A)

def portionAt := strip ha A (h.value x α)

def piece (p : Y → N Graph) :=
  if hA : ∃ i, A = {i} then
    p hA.choose + (portionAt ha h α A x - portionAt ha h 0 A x)
  else portionAt ha h α A x

theorem single (p : Y → N Graph) (i : Y) :
    piece ha h α {i} x p = p i + (portionAt ha h α {i} x - portionAt ha h 0 {i} x) := by
  have hi : ∃ j : Y, ({i} : Finset Y) = {j} := ⟨i,rfl⟩
  rw [piece,dite_eq_left hi,(Finset.singleton_inj.mp hi.choose_spec).symm]

theorem many (p : Y → N Graph) (hA : 2 ≤ A.card) :
    piece ha h α A x p = portionAt ha h α A x := by
  refine dite_eq_right ?_
  rintro ⟨i,rfl⟩
  simp at hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
