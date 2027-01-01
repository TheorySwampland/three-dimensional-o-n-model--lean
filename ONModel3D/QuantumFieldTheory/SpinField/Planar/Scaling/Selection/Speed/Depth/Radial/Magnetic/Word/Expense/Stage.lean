module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Self

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed depth the physical sensor and the formal table supply a single, equivariant predictor at every intermediate diameter. -/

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
open Chain.Scale.Report.Gain
open Recovery.Letter (Sensor)
open TreeJet.Elevation (height)
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {w : Price ν m ε} {n : ℕ} {h : Position m j d p}
local notation "O" => Report A m j d p
local notation "E" => action β R.2

structure Stage (w : Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (j k L : ℕ) (γ η : ℝ)
    (Q : Model (↥(box (Survey.extentBox m j)) → A)) : Prop where
  level : 1 ≤ L
  tolerance : 0 ≤ η
  sensor : ∃ U : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader U) ∧ Measured U ν Q
  respects : Respects β K
  symmetric : ∀ a : Group3, a.1 = 1 → Invariant Q k (action β (box (Survey.extentBox m j)) a)
  transfer : Transferable K (Layout.budget m 1) j k γ w.δ η Q

def Price.start (w : Price ν m ε) (j : ℕ) : ℝ :=
  3 * (w.C * (3 * ((width m * (32*thickness 4 j) * w.step:ℕ) : ℝ)))

theorem Price.start_pos (w : Price ν m ε) (j : ℕ) : 0 < w.start j := by
  have h₁ := w.growth.constant_pos
  have h₂ := Block.width_pos m
  have h₃ := Layout.Room.positive j
  have h := w.wide
  have : 0 < w.step := by omega
  unfold Price.start
  positivity

theorem Price.first (w : Price ν m ε) (h : Position m j d p) (hL : 1 ≤ L)
    (ht : d / w.step < width m * (32*thickness 4 j)) :
    3 * leg ν L ≤ w.start j * leg ν (d*width L) := by
  have hw : 0 < w.step := by have := w.wide; omega
  have h₁ := (Nat.div_lt_iff_lt_mul hw).mp ht
  have h₂ : d*width L ≤ 3 * (width m * (32*thickness 4 j) * w.step) * L := by
    rw [mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul h₁.le (by unfold width; omega)
  have h₃ : L ≤ d*width L :=
    (show L ≤ width L by unfold width; omega).trans
      (Nat.le_mul_of_pos_left _ (by have := h.room.minimum; omega))
  rw [Price.start,mul_assoc 3]
  refine mul_le_mul_of_nonneg_left (compare w.growth hL h₃ ?_) (by norm_num)
  exact_mod_cast h₂

def ceiling (n : ℕ) (Z : ℝ) := 3^(n+1)*Z

structure Forecast (h : Position m j d p) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (Q : Model (↥(box (extentBox m j)) → A)) (k : ℕ) (γ η : ℝ)
    (P : Kernel (↥(box (extentBox m j)) → A) I) (f : Fin 2 → I → Direction)
    (u : Fin 2 → Report A m j d p → Direction) (G H : ℝ) : Prop where
  colored : Colored (action β (Layout.report m j d p).2) k u
  bound : ∀ i z, testNorm k γ (u i z) ≤ G
  away : ∀ {J : Type} [Fintype J] {V : Kernel (↥(box (Survey.extentBox m j)) → A) J},
    V.Uses (outer m j d p : Set Site)ᶜ → ∀ i,
      (∑ y, testNorm k γ (fiber Q P V (f i) y -
        fiber Q (h.read hc) V (u i) y)) ≤ η*H
  own : ∀ i, (∑ y, testNorm k γ (fiber Q P (h.read hc) (f i) y -
    Expense.entry Q (h.read hc) (u i) y)) ≤ η*H

namespace Stage

variable (a : Stage w hc β j k L γ η Q)
include a

theorem signed (h : Position m j d p)
    (hp : ∀ g : Group3, g.1 = 1 → Commutes P (action β S g) (e g))
    (hf : Colored e k f) :
    Colored E k (fun i => Q.predict (h.read hc) P k γ w.δ (f i)) :=
  hf.step a.symmetric (fun _ hg => sample_action a.respects hg _) hp _ _

theorem contracts (h : Position m j d p) (u : Position m j r p) (hs : 16*r ≤ d) :
    Contracts Q (h.read hc) (u.read hc) (action β (Layout.report m j r p).2 halfTurn)
      (2 * (w.W * leg ν (height L d) / leg ν (r*width L))) := by
  obtain ⟨U,hU,hq⟩ := a.sensor
  have h₁ : 1 ≤ r*width L := Nat.mul_pos (by have := u.room.minimum; omega) (Block.width_pos _)
  have h₂ : r*width L ≤ height L d := Nat.mul_le_mul_right _ (by omega : r ≤ d/16)
  have h₃ : (h.read hc).Uses (Layout.inner m j d p : Set Site)ᶜ :=
    (h.annular hc).uses.mono fun _ hx => hx.2
  have h₄ : Disjoint (outer m j r p : Set Site) (Layout.inner m j d p : Set Site)ᶜ :=
    disjoint_compl_right.mono_left (Finset.coe_subset.mpr (h.nested u (by omega)))
  exact physical w.growth.free (Trace.flips_covariant hU) hq h₂ (w.wired (center 0 L p) _ _ h₁ h₂)
    (zero_le_one.trans w.bound) (u.packet hc).uses h₃ h₄ (u.tile L) (h.hidden L)
    (sample_action a.respects (g := halfTurn) rfl _)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
