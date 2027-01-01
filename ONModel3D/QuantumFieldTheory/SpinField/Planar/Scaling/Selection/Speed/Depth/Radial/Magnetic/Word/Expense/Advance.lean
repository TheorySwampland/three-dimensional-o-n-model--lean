module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the errors of successive conditional predictions in the same cylinder law, including a final test of the observing shell itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η ε : ℝ}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "W" => StateSpace A m j
local notation "Outside" => (Layout.outer m j d p : Set Site)ᶜ
variable {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J} {Q : Model (↥(box (extentBox m j)) → A)}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}

open Stress.Fixed.Construction.Mesh.Root
open NonGaussian (betaChi)
open Chain.Scale.Report.Gain (Flips)
open Recovery.Letter (Sensor)
open TreeJet.Elevation (height)
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {w : Price ν m ε} {n : ℕ} {h : Position m j d p}
local notation "O" => Report A m j d p
local notation "E" => action β R.2

theorem sum_triangle {F G U : I → Direction}
    (hf : (∑ i, testNorm k γ (F i - G i)) ≤ M)
    (hg : (∑ i, testNorm k γ (G i - U i)) ≤ M) (hm : 0 ≤ M) :
    (∑ i, testNorm k γ (F i - U i)) ≤ 3*M := by
  refine le_trans ?_ ((add_le_add hf hg).trans (by linarith only [hm] : M+M ≤ 3*M))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := map_add_le_add (testNorm k γ) (F i-G i) (G i-U i)
  rwa [sub_add_sub_cancel] at he

namespace Forecast

variable {u : Fin 2 → Report A m j d p → Direction}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem test (a : Forecast h hc β Q k γ η P f u Z N) (hv : V.Uses Outside)
    (v : J → Direction) (hM : 0 ≤ M) (hV : ∀ y, testNorm k γ (v y) ≤ M) (i : Fin 2) :
    testNorm k γ (Q.law (report P (f i) * report V v) -
      Q.law (report (h.read hc) (u i) * report V v)) ≤ η*N*M := by
  rw [tested,tested]
  exact test_difference hV hM (a.away hv i)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem self (a : Forecast h hc β Q k γ η P f u Z N)
    (v : O → Direction) (hM : 0 ≤ M) (hV : ∀ y, testNorm k γ (v y) ≤ M) (i : Fin 2) :
    testNorm k γ (Q.law (report P (f i) * report (h.read hc) v) -
      Q.law (report (h.read hc) (u i * v))) ≤ η*N*M := by
  rw [tested,scored]
  exact test_difference hV hM (a.own i)

end Forecast

namespace Stage

variable (a : Stage w hc β j k L γ η Q)
include a

theorem start (h : Position m j d p) (hp : Input hc β j p P e)
    (hf : Colored e k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    Forecast h hc β Q k γ η P f (fun i => Q.predict (h.read hc) P k γ w.δ (f i))
      (3*Z) (3*Z) := by
  have he : η*Z ≤ η*(3*Z) :=
    mul_le_mul_of_nonneg_left (by linarith only [hz]) a.tolerance
  refine ⟨a.signed h hp.action hf,fun i o => Q.predict_bound (h.read hc) P
    w.tolerance.le w.small _ (hb i) o (h.charge hc Q o),?_,?_⟩
  · intro J _ V hv i
    exact (outside_error (a.transfer (hp.opening h hv)) (hb i) hz).trans he
  intro i
  exact (self_error (a.transfer (hp.opening h (empty_uses _))) (hb i) hz).trans he

theorem advance (h : Position m j d p) (v : Position m j r p) (hs : 16*r ≤ d)
    {u : Fin 2 → Report A m j r p → Direction}
    (hu : Forecast v hc β Q k γ η P f u Z Z) (hz : 0 ≤ Z) :
    Forecast h hc β Q k γ η P f
      (fun i => Q.predict (h.read hc) (v.read hc) k γ w.δ (u i)) (3*Z) (3*Z) := by
  have h₁ := h.near_previous hc v (by omega)
  have h₂ : (h.read hc).Uses (outer m j r p : Set Site)ᶜ :=
    (h.annular hc).uses.mono (fun _ hx hy => hx.2 (h.nested v (by omega) hy))
  refine ⟨a.signed h (fun _ hg => sample_action a.respects hg _) hu.colored,
    fun i o => Q.predict_bound (h.read hc) (v.read hc)
      w.tolerance.le w.small _ (hu.bound i) o (h.charge hc Q o),?_,?_⟩
  · intro J _ V hv i
    have hv' := hv.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
      ((h.nested v (by omega)).trans Position.narrow)))
    have he := outside_error (a.transfer (h.following hc h₁.bundle hv)) (hu.bound i) hz
    rw [mul_left_comm η]
    exact sum_triangle (hu.away hv' i) he (mul_nonneg a.tolerance hz)
  intro i
  have he := self_error (a.transfer (h.following hc h₁.bundle (empty_uses _))) (hu.bound i) hz
  rw [mul_left_comm η]
  exact sum_triangle (hu.away h₂ i) he (mul_nonneg a.tolerance hz)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
