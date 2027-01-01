module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Through any chosen aperture, the physical magnetic units telescope along the entire sequence of odd intermediate rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1500000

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

namespace Stage

variable (a : Stage w hc β j k L γ η Q)
include a

theorem raise (h : Position m j d p) (v : Position m j r p)
    (hs : 16*r ≤ d) (hd : d ≤ 2*w.step*r)
    {u : Fin 2 → Report A m j r p → Direction}
    (hu : Colored (action β (Layout.report m j r p).2) k u)
    (hM : 0 ≤ M)
    (hb : ∀ i z, testNorm k γ (u i z) * leg ν L ≤ M * leg ν (r*width L))
    (i : Fin 2) (z : O) :
    testNorm k γ (Q.predict (h.read hc) (v.read hc) k γ w.δ (u i) z) * leg ν L ≤
      M * exp (ε*w.q) * leg ν (d*width L) := by
  have hL := leg_pos w.growth.free L
  have h₁ := leg_pos w.growth.free (r*width L)
  have h₂ := leg_pos w.growth.free (height L d)
  have hp := zero_le_one.trans w.bound
  have he := (a.contracts h v hs).predict (by positivity) (hu.odd i)
    (fun y => (le_div_iff₀ hL).mpr (hb i y)) w.tolerance.le w.small z (h.charge hc Q z)
  refine (mul_le_mul_of_nonneg_right he hL.le).trans ?_
  rw [mul_assoc,div_mul_cancel₀ _ hL.ne',mul_left_comm _ M,mul_assoc M]
  exact mul_le_mul_of_nonneg_left
    (w.ratio h (by have := v.room.minimum; omega) hs hd L) hM

theorem path (h : Position m j d p) (hp : Input hc β j p P e)
    (hf : Colored e k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    ∃ n : ℕ, w.step^n ≤ d ∧ ∃ u : Fin 2 → Report A m j d p → Direction,
      Forecast h hc β Q k γ η P f u (ceiling n Z) (ceiling n Z) ∧
      ∀ i z, testNorm k γ (u i z) * leg ν L ≤
        Z * w.start j * exp (ε*w.q)^n * leg ν (d*width L) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases ht : d / w.step < width m * (32*thickness 4 j)
    · have hu := a.start h hp hf hz hb
      refine ⟨0,by rw [pow_zero]; have := h.room.minimum; omega,
        fun i => Q.predict (h.read hc) P k γ w.δ (f i),?_,?_⟩
      · simpa only [ceiling,pow_one,zero_add] using hu
      intro i z
      rw [pow_zero,mul_one,mul_assoc Z]
      refine (mul_le_mul_of_nonneg_right (hu.bound i z) (leg_pos w.growth.free _).le).trans ?_
      rw [mul_comm 3,mul_assoc]
      exact mul_le_mul_of_nonneg_left (w.first h a.level ht) hz
    let r := d / w.step
    have v := h.subposition (Nat.div_le_self _ _) (le_of_not_gt ht)
    have hr : 0 < r := by have := v.room.minimum; omega
    have h₁ : 16*r ≤ d :=
      (Nat.mul_le_mul_right r w.wide).trans (Nat.mul_div_le d w.step)
    have h₂ : d ≤ 2*w.step*r := by
      have hm : d < (r+1)*w.step := (Nat.div_lt_iff_lt_mul
        (by have := w.wide; omega : 0 < w.step)).mp (Nat.lt_succ_self r)
      rw [mul_right_comm]
      exact hm.le.trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨n,hn,u,hu,hh⟩ := ih r (by omega) v
    have he : w.step^(n+1) ≤ d := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ hn).trans (Nat.mul_div_le d w.step)
    have hZ : 0 ≤ ceiling n Z := by unfold ceiling; positivity
    refine ⟨n+1,he,fun i => Q.predict (h.read hc) (v.read hc) k γ w.δ (u i),?_,?_⟩
    · rw [show ceiling (n+1) Z = 3*ceiling n Z by
        unfold ceiling; rw [pow_succ' _ (n+1),mul_assoc]]
      exact a.advance h v h₁ hu hZ
    intro i z
    rw [pow_succ,← mul_assoc (Z*w.start j)]
    have := w.start_pos j
    exact a.raise h v h₁ h₂ hu.colored (by positivity) hh i z

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
