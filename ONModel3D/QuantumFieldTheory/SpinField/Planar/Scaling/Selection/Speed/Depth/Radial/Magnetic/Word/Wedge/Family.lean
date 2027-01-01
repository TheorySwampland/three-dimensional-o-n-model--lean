module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Iterate
import Mathlib.Tactic.Positivity

/-! The physical finite records give a simultaneous cost sequence at all allowable radii. Choose the projections for both sources before estimating any Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries Expense
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k n : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η ε : ℝ}
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "W" => StateSpace A m j
variable {P : TreeJet.Kernel (Expense.StateSpace A m j) I}
    {V : TreeJet.Kernel (Expense.StateSpace A m j) J} {Q : TreeJet.Model (Expense.StateSpace A m j)}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}
    {w : Expense.Price ν m ε} {h : Expense.Position m j d p} {u : Expense.Position m j r p}
local notation "O" => Expense.Report A m j d p
local notation "U" => Expense.Report A m j r p
local notation "T" => h.read hc
local notation "Y" => u.read hc

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

open Real (exp exp_pos)

def scale (ν : State) (L d j : ℕ) (ε : ℝ) :=
  exp (2*ε*j) * leg ν (d*width L) / leg ν L

abbrev Family (A : Type) (m j : ℕ) (p : Site) :=
  ∀ d : ℕ, Position m j d p → Fin 2 → Expense.Report A m j d p → Direction

def MeasuredFamily (h : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (Q : Model W) (k L : ℕ) (ν : State) (γ η ε : ℝ)
    (P : Kernel W I) (f : Fin 2 → I → Direction) (X : Family A m j p) :=
  ∀ d (u : Expense.Position m j d p),
    Expense.Forecast u h β Q k γ η P f (X d u) (exp (10*j)) (exp (10*j)) ∧
    ∀ i z, testNorm k γ (X d u i z) ≤ scale ν L d j ε

theorem family (a : Expense.Stage w hc β j k L γ η Q)
    (ht : w.Late j Z) (hp : Input hc β j p P e)
    (hf : Colored e k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    ∃ X : Family A m j p, MeasuredFamily hc β Q k L ν γ η ε P f X := by
  choose n hn X hX hh using fun d (u : Expense.Position m j d p) => a.path u hp hf hz hb
  refine ⟨X,fun d u => ?_⟩
  obtain ⟨h₁,h₂⟩ := ht.allowance hz u (hn d u)
  refine ⟨raise (hX d u) a.tolerance h₂ h₂,fun i z => ?_⟩
  exact (le_div_iff₀ (leg_pos w.growth.free L)).mpr
    ((hh d u i z).trans (mul_le_mul_of_nonneg_right h₁ (leg_pos w.growth.free _).le))

variable {X Y₀ : Family A m j p} {v : Fin 2 → J → Direction} {α : ℝ}

def costs (hc : Meet.Mixing.Interior K) (Q : Model W) (γ : ℝ)
    (X Y₀ : Family A m j p) (i : Fin 2) : Costs m j p :=
  fun d u n => previous Q (u.read hc) n γ (X d u i) (Y₀ d u i)

set_option maxHeartbeats 1600000 in
theorem sequence (a : Expense.Stage w hc β j k L γ η Q)
    (ht : TreeJet.StableLaw K (Layout.budget m 1) j k γ (tolerance k) η Q)
    (hU : Single.Uniform ν α N) (hm : TreeJet.Forward ν M)
    (hγ : 0 < γ) (hx : MeasuredFamily hc β Q k L ν γ η ε P f X)
    (hy : MeasuredFamily hc β Q k L ν γ η ε V v Y₀) (i : Fin 2) :
    Iterates ν L k α M N w.W ε η (costs hc Q γ X Y₀ i) := by
  refine ⟨fun _ _ => previous_zero ..,?_⟩
  intro n hn d h r u hs
  simp only [costs,previous_succ]
  have hF : 0 ≤ scale ν L r j ε := (div_pos
    (mul_pos (exp_pos _) (leg_pos w.growth.free _)) (leg_pos w.growth.free _)).le
  exact recurrence a hs ht hU hm (exp_pos _).le hF hγ (hx d h).1 (hy d h).1
    (hx r u).1 (hy r u).1 (hx r u).2 (hy r u).2 hn i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
