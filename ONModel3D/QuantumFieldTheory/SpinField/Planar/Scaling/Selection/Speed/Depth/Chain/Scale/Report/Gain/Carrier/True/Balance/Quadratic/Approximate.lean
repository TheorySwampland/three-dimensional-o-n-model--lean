module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Summable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Accumulate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! For the one-step comparison, remove a constant and a finite
family of unit translation differences before interpolating. The size of
the constant is irrelevant to the localized differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Tier (Slim lo)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {X Y Z : Hilbert p} {k m n N : ℕ} {d D c C M : ℝ}

open Critical.Cut (box_subset)

variable {B : ↥(box 1) → Hilbert p} {R : Site → Hilbert p}

def ApproxShifts (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (k : ℕ)
    (d D ε : ℝ) (X : Hilbert p) : Prop :=
  ∃ (a : ℝ) (B : ↥(box 1) → Hilbert p), (∀ u, Slim hp k d D (B u)) ∧
    NormLE p k ε (X - (a • (Hilbert.tests p).one + flow hh B))

variable {ε ε' : ℝ}

theorem ApproxShifts.mono (hx : ApproxShifts hh hp k d D ε X)
    (hc : c ≤ d) (hD : D ≤ C) (he : ε ≤ ε') : ApproxShifts hh hp k c C ε' X := by
  obtain ⟨a,B,hB,he'⟩ := hx
  exact ⟨a,B,fun u => (hB u).mono hc hD,he'.mono he⟩

theorem ApproxShifts.sub (hx : ApproxShifts hh hp k d D ε X)
    (hy : ApproxShifts hh hp k d C ε' Y) (hk : 1 ≤ k) :
    ApproxShifts hh hp k d (D+C) (ε+ε') (X-Y) := by
  obtain ⟨a,B,hB,hb⟩ := hx
  obtain ⟨a',B',hB',hb'⟩ := hy
  refine ⟨a-a',fun u => B u - B' u,fun u => ?_,?_⟩
  · dsimp only
    rw [sub_eq_add_neg]
    exact (hB u).add hk ((hB' u).neg hk)
  rw [← flow_sub,sub_smul,← add_sub_add_comm,sub_sub_sub_comm]
  exact hb.sub hb' hk

theorem slim_remove_scalar (hx : Slim hp k d D X) {a : ℝ}
    (he : NormLE p k ε (X - a • (Hilbert.tests p).one)) (hε : ε ≤ D) :
    Slim hp k d D (X - a • (Hilbert.tests p).one) := by
  have ho (j : ℕ) : lo hp j (Hilbert.tests p).one = (Hilbert.tests p).one := by
    rw [← Feedback.expand_one p (box j)]
    exact (Hilbert.sample p hp).localize_expand subset_rfl _
  refine ⟨he.mono hε,fun j => ?_⟩
  rw [map_sub,map_sub,map_smul,map_smul,ho,ho,sub_sub_sub_cancel_right]
  exact hx.step j

theorem ApproxShifts.remove {e : ℝ} (h : ApproxShifts hh hp (2*k) d D ε (X-Y))
    (hk : 1 ≤ k) (hd : 0 < d) (ht : Slim hp (2*k) d C (X-Y))
    (hC : C+flowCost d D ≤ M) (he : ε ≤ M)
    (hD : D*exp d*(1-exp (-(d/2)))⁻¹ ≤ e) :
    ∃ Z, Slim hp (2*k) d M Z ∧ NormLE p (2*k) ε Z ∧
      Couple.Shifts hh (2*k) (d/2) e (X-(Y+Z)) := by
  obtain ⟨a,B,hB,hz⟩ := h
  let Z := X-Y-flow hh B-a • (Hilbert.tests p).one
  have hi : NormLE p (2*k) ε Z := by
    unfold Z
    rwa [sub_sub (X-Y) (flow hh B),add_comm (flow hh B)]
  have hv := ht.add (by omega) ((flow_slim hh (by omega) hd hB).neg (by omega))
  rw [← sub_eq_add_neg] at hv
  refine ⟨Z,slim_remove_scalar (hv.mono le_rfl hC) hi he,hi,?_⟩
  obtain ⟨w,b,hb,hw⟩ := (shifts_flow hk hd hB hh).mono le_rfl le_rfl hD
  refine ⟨a+w,b,hb,?_⟩
  unfold Z
  rw [hw,add_smul]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
