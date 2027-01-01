module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Visit
import Mathlib.Tactic.Linarith

/-! A hit of the original survey becomes an observable of the
complete raw region and the top private atoms only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

open LayerBridge.Exterior (read)
open Raw (Draw Weight Evidence)
open Recovery.Letter (Word)
open Joining.Experiment.Layout (coercePattern coerce_measurable)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {u : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o)} {d : ℕ}

local notation "X₀" => Draw L.region (L.State B U)
local notation "X₁" => Draw (Layout.region L₁) (Layout.State L₁ B U)
local notation "point₁" => point (L₁) ℓ (k+1)
variable [Nonempty U] {b : U → B}

def Nearby (u : T₀) (f : X₁ → ℝ) : Prop :=
  ∀ x y, (∀ z : ↥(L₁).region, dist (point₁ (source (up u).val)) (loc m ℓ (k+1) z.val) ≤
    2*R → x.1 z = y.1 z) →
    (∀ i, (L₁).level i = k+1 → dist (point₁ (source (up u).val)) (point₁ i) ≤
      2*R → x.2 i = y.2 i) → f x = f y

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {s : List (History.Stage (Word B m × U))}
    {J : Evidence (L.State B U)} {ν : Weight L.region (L.State B U)} {θ : ℝ}

theorem nearby (g : Scene L (w) 0 v R o σ)
    (mask : Issue L s.length → Prop) (u : Query L s.length (w) 0 v R o) :
    Nearby u (((spots g J mask u).probe σ b s ν).hit θ ∘ shrink L k b) := by
  intro x y hx hy
  apply Raw.Probe.hit_eq
  apply ((spots g J mask u).wall σ b ν (fits g 1 mask J u)).same
  apply total_same.mpr
  constructor
  · intro j hj
    change coercePattern (L.region_eq _) x.1 j = coercePattern (L.region_eq _) y.1 j
    rw [coerce_apply,coerce_apply]
    exact hx _ (spin_close (u := u) (le_trans (by decide) g.big) hj)
  intro i hi
  have hl := bottom (u := u) (only_group (u := u) hi)
  rcases i with p|z
  · change (L.embedding k).project b x.2 (.inl p) = (L.embedding k).project b y.2 (.inl p)
    rw [at_node,at_node]
    exact congrArg b (hy _ rfl ((atom_close (u := u) hi).trans (by
      linarith only [Nat.cast_nonneg (α := ℝ) R])))
  exact (Nat.succ_ne_zero _ hl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
