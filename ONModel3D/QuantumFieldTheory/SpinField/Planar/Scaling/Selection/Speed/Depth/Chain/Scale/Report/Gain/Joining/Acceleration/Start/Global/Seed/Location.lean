module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Placed

/-! Propagate local geometric validity through every insertion history and all of its real sums. A defect larger than the current order excludes all invalid output graphs. -/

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

variable {L : Cell n → Kernel (Cell n) Unit M n}
    (h : Bound a θ (Fintype.card (Cell n)) B (menu L))
    (g : Rule a θ B L)
    (ha : M.loss ≤ a.val)
    (x : ℕ → N (Surface.State (Cell n) Unit M n)) (α : ℝ)
    (hx : ∀ l, Placed (x l))

def defect (m : ℕ) (w : W) := if Located w then 0 else m+1

theorem Placed.grade {μ : N W} (hμ : Placed μ) (m l : ℕ) :
    μ ∈ Activation.grade (defect m) l :=
  fun f hf => hμ f fun w hw => hf w (by simp only [defect,hw,ite_true,Nat.zero_le])

theorem Placed.of_grade {μ : N W} {m l : ℕ} (hl : l ≤ m)
    (hμ : μ ∈ Activation.grade (defect m) l) : Placed μ := by
  intro f hf
  exact hμ f fun w hw => hf w (by
    by_contra hx
    rw [defect,ite_eq_right hx] at hw
    omega)

include g

theorem Rule.menu_placed (u : Wide) (i : ℕ) {w : W} (hw : Located w) :
    Placed (menu L u i w) :=
  Placed.sum univ (fun p _ => g.placed p u i w hw)

theorem Rule.defect_grade (m : ℕ) (u : Wide) (i : ℕ) (w : W) :
    menu L u i w ∈ Activation.grade (defect m) (defect m w+1) := by
  by_cases hw : Located w
  · exact (g.menu_placed u i hw).grade m (defect m w+1)
  intro f hf
  have he : f = 0 := Table.ext fun t => hf t (by
    rw [defect,defect,ite_eq_right hw]
    split <;> omega)
  rw [he,map_zero]

include hx

theorem history_placed (m l k j : ℕ) : Placed (h.history x m l k j) :=
  Placed.of_grade le_rfl (h.history_mem x (defect (l+k))
    (h.operation_local _ (g.defect_grade _) m) ((hx l).grade (l+k) l) k j)

theorem reverse_placed (m : ℕ) : Placed (h.reverse x α m) :=
  Placed.of_grade le_rfl (h.reverse_mem x α (defect m)
    (h.operation_local _ (g.defect_grade m) m) (fun l => (hx l).grade m l))

theorem value_placed : Placed (h.value x α) :=
  Placed.tsum (reverse_placed h g x α hx)

open Pressure.Convolution (Carried)

theorem portion_carried (A : Finset Y) :
    Carried (M.Valid Cell.center σ A) (portionAt ha h α A x) :=
  Placed.strip (value_placed h g x α hx) ha A

theorem piece_carried (A : Finset Y) (p : Y → N Graph)
    (hp : ∀ i, Carried (M.Valid Cell.center σ {i}) (p i)) :
    Carried (M.Valid Cell.center σ A) (piece ha h α A x p) := by
  unfold piece
  split
  · next hA =>
    have he : Carried (M.Valid Cell.center σ A) (p hA.choose) :=
      (congrArg (fun V => Carried (M.Valid Cell.center σ V) (p hA.choose)) hA.choose_spec).mpr (hp hA.choose)
    exact he.add ((portion_carried h g ha x α hx A).sub (portion_carried h g ha x 0 hx A))
  exact portion_carried h g ha x α hx A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
