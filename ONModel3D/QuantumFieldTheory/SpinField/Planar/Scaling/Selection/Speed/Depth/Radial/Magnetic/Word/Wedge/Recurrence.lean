module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Step
import Mathlib.Tactic.Positivity

/-! A physical long step costs one genuinely faster mode, a lower-order area and an arbitrarily accurate comparison of measured records. -/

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

variable {x x' : Fin 2 → Expense.Report A m j d p → Direction} {y y' : Fin 2 → Expense.Report A m j r p → Direction}
    {v : Fin 2 → J → Direction} {F : ℝ}

set_option maxHeartbeats 2000000 in
theorem recurrence {α : ℝ} (a : Expense.Stage w hc β j k L γ η Q) (hs : 16*r ≤ d)
    (ht : TreeJet.StableLaw K (Layout.budget m 1) j k γ (tolerance k) η Q)
    (hU : Single.Uniform ν α N) (hm : TreeJet.Forward ν M)
    (hz : 0 ≤ Z) (hF : 0 ≤ F) (hγ : 0 < γ)
    (hf : Expense.Forecast h hc β Q k γ η P f x Z Z)
    (hg : Expense.Forecast h hc β Q k γ η V v x' Z Z)
    (hf₁ : Expense.Forecast u hc β Q k γ η P f y Z Z)
    (hg₁ : Expense.Forecast u hc β Q k γ η V v y' Z Z)
    (hf' : ∀ i z, testNorm k γ (y i z) ≤ F)
    (hg' : ∀ i z, testNorm k γ (y' i z) ≤ F)
    (hn : n ≤ k) (i : Fin 2) :
    let χ := 2 * (w.W * leg ν (height L d) / leg ν (r*width L))
    let E := (n+1:ℝ)*(M*N*Single.price ν α (r*width L) (height L d)*F)
    area Q T n γ (x i) (x' i) ≤ 2*(E*(χ*F)+(χ*F+E)*E) +
      10 * previous Q Y n γ (y i) (y' i) + 128*((k:ℝ)+1)*η*Z^2 := by
  obtain ⟨H,hH⟩ := Wedge.ring a h u hs hU hm
  have hW := zero_le_one.trans w.bound
  have hl := leg_pos w.growth.free (r*width L)
  have hd := leg_pos w.growth.free (height L d)
  exact (joined a hs ht hz hf hg hf₁ hg₁ hn i).trans (add_le_add
    (step (by positivity) (a.contracts h u hs) hH (h.charge hc Q) hγ
      w.tolerance.le w.small hn hf₁.colored hg₁.colored hF
      (fun l z => (mono hn _ _).trans (hf' l z))
      (fun l z => (mono hn _ _).trans (hg' l z)) i) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
