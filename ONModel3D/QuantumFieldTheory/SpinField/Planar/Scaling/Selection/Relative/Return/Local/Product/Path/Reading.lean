module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! The initial product is translation invariant. At later stages,
the representatives give the same reading and the observation
increments are the actual one-step splitting defects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates packet_stationary_read)
open Letter.Center (reading)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap shiftMap_add)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Band.Path (placed placed_digit walk walk_zero walk_succ)
open Digit.Hole (ancestor_zero digit)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
  {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

def observation (J : List (Fin q)) (f : Fin q → Test) (x : Fin q → Site) :=
  a.eval M (reading s.dynamics.Q (groupedSeries s J f x))

def stage (J : List (Fin q)) (f : Fin q → Test) (x : Fin q → Site) (c : Site) (t : ℕ) :=
  observation a M J (fun i => walk s (x i+c) t (f i)) (placed m c t x)

private theorem series_shift_add (z y : Site) (f : Test) :
    linear (S z) (linear (S y) f) = linear (S (z+y)) f := by
  apply Series.ext
  intro d
  rw [term_linear,term_linear,term_linear,shiftMap_add,LinearMap.comp_apply]

private theorem group_agrees (J : List (Fin q)) {f g : Fin q → Test} {x y : Fin q → Site}
    (h : ∀ i, Agrees a M (linear (S (x i)) (f i)) (linear (S (y i)) (g i))) :
    Agrees a M (groupedSeries s J f x) (groupedSeries s J g y) := by
  induction J with
  | nil => exact Agrees.refl _
  | cons i J ih =>
    rw [groupedSeries_cons,groupedSeries_cons]
    exact (h i).product ih

theorem stage_zero (J : List (Fin q)) (f : Fin q → Test) (x : Fin q → Site) (c : Site) :
    stage a M J f x c 0 = observation a M J f x := by
  unfold stage observation
  simp only [walk_zero]
  have hc : placed m c 0 x = fun i => c+x i := by
    funext i
    change Digit.Hole.ancestor m 0 (x i+c) = c+x i
    rw [ancestor_zero,add_comm]
  rw [hc,← groupedSeries_shift,reading_translate s]

theorem stage_eq (J : List (Fin q)) (f : Fin q → Test) (x : Fin q → Site) (c : Site) (t : ℕ) :
    stage a M J f x c t =
      observation a M J (fun i => representative a M (walk s (x i+c) t (f i))) (placed m c t x) := by
  exact (group_agrees a M J (fun i =>
    (representative_agrees a M (walk s (x i+c) t (f i))).symm.map
      (linear (S (placed m c t x i))))).scalar (reading s.dynamics.Q)

theorem stage_step (J : List (Fin q)) (f : Fin q → Test) (x : Fin q → Site) (c : Site) (t : ℕ) :
    stage a M J f x c t - stage a M J f x c (t+1) =
      a.eval M (reading s.dynamics.Q
        (stepError s J (fun i => pathInput a M (x i+c) t (f i)) (placed m c (t+1) x))) := by
  let g (i : Fin q) := pathInput a M (x i+c) t (f i)
  let y := placed m c (t+1) x
  have h₁ : Agrees a M
      (groupedSeries s J (fun i => walk s (x i+c) t (f i)) (placed m c t x))
      (groupedSeries s J g (fun i => width m • y i)) := by
    apply group_agrees
    intro i
    have h := (representative_agrees a M (walk s (x i+c) t (f i))).symm.map
      (linear (S (placed m c t x i)))
    have he : linear (S (width m • y i)) (g i) =
        linear (S (placed m c t x i)) (representative a M (walk s (x i+c) t (f i))) := by
      dsimp only [y,g,pathInput]
      rw [series_shift_add,placed_digit]
    rwa [he]
  have h₂ : Agrees a M
      (groupedSeries s J (fun i => walk s (x i+c) (t+1) (f i)) y)
      (groupedSeries s J (fun i => posterior s (g i)) y) := by
    apply group_agrees
    intro i
    rw [walk_succ]
    exact (((representative_agrees a M (walk s (x i+c) t (f i))).symm.map
      (linear (S (digit m t (x i+c))))).map (posterior s)).map (linear (S (y i)))
  have hpre : stage a M J f x c t =
      a.eval M (reading s.dynamics.Q (posterior s (groupedSeries s J g (fun i => width m • y i)))) :=
    (h₁.scalar (reading s.dynamics.Q)).trans
      (packet_stationary_read s a M (groupedSeries s J g (fun i => width m • y i)))
  have hnext : stage a M J f x c (t+1) =
      a.eval M (reading s.dynamics.Q (groupedSeries s J (fun i => posterior s (g i)) y)) :=
    h₂.scalar (reading s.dynamics.Q)
  change _ - _ = a.eval M (reading s.dynamics.Q (stepError s J g y))
  rw [hpre,hnext,stepError,map_sub,map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
