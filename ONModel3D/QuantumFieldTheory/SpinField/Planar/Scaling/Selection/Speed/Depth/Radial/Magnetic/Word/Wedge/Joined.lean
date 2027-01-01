module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Advance
import Mathlib.Tactic.Positivity

/-! Compare the iterated projection on a physical ring with a single long projection of the inner record. The comparison uses equality of the measured sources at that ring. -/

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

variable {x : Fin 2 → Expense.Report A m j d p → Direction} {y : Fin 2 → Expense.Report A m j r p → Direction}
    {G H : ℝ}

set_option maxHeartbeats 1200000 in
omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem raise (a : Expense.Forecast h hc β Q k γ η P f x G H)
    (hη : 0 ≤ η) (hg : G ≤ Z) (hh : H ≤ Z) :
    Expense.Forecast h hc β Q k γ η P f x Z Z where
  colored := a.colored
  bound i z := (a.bound i z).trans hg
  away hv i := (a.away hv i).trans (mul_le_mul_of_nonneg_left hh hη)
  own i := (a.own i).trans (mul_le_mul_of_nonneg_left hh hη)

set_option maxHeartbeats 1200000 in
omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem own_record (a : Expense.Forecast h hc β Q k γ η P f x G H) (i : Fin 2) :
    Matches Q (h.read hc) k γ (x i)
      (fun g => Q.law (report P (f i) * report (h.read hc) g)) (η*H) := by
  intro g hg
  exact (a.self g zero_le_one hg i).trans_eq (mul_one _)

variable {v : Fin 2 → J → Direction}
    {x' : Fin 2 → Expense.Report A m j d p → Direction} {y' : Fin 2 → Expense.Report A m j r p → Direction}

set_option maxHeartbeats 1200000 in
theorem joined (a : Expense.Stage w hc β j k L γ η Q) (hs : 16*r ≤ d)
    (ht : TreeJet.StableLaw K (Layout.budget m 1) j k γ (tolerance k) η Q) (hz : 0 ≤ Z)
    (hf : Expense.Forecast h hc β Q k γ η P f x Z Z)
    (hg : Expense.Forecast h hc β Q k γ η V v x' Z Z)
    (hf₁ : Expense.Forecast u hc β Q k γ η P f y Z Z)
    (hg₁ : Expense.Forecast u hc β Q k γ η V v y' Z Z)
    (hn : n ≤ k) (i : Fin 2) :
    area Q T n γ (x i) (x' i) ≤
      area Q T n γ (Q.predict T Y k γ w.δ (y i)) (Q.predict T Y k γ w.δ (y' i)) +
        128*((k:ℝ)+1)*η*Z^2 := by
  have hf' := a.advance h u hs hf₁ hz
  have hg' := a.advance h u hs hg₁ hz
  exact cross (own_record hf i) (own_record hf' i) (own_record hg i) (own_record hg' i)
    (faithful h hc ht) hz (hf.bound i) (hg.bound i) (hf'.bound i) (hg'.bound i) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
