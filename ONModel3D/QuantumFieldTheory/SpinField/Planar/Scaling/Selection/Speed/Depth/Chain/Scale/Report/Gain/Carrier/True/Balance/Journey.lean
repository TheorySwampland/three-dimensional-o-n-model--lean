module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Projected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cost of a segment of a chain has a local part and a sum of
translation differences. Both the costs and their error bounds add. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Meet.Reading (Hilbert)
open Tier (drop exch Slim lo Glides Stair through)
open NonGaussian Filter
open Real (exp)
open scoped Topology

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {O : Sensor B 0 L} {p : Letters B} {κ δ d d' A A' M : ℝ}
    {h : Reported ν p O κ δ} {hh : Homogeneous p} {k n : ℕ}
    {f g : Payment X} {Z Z' : Hilbert p}

def Priced (h : Reported ν p O κ δ) (hh : Homogeneous p) (D : Sensor X 0 L) (b : X → B)
    (k : ℕ) (d A : ℝ) (f : Payment X) (Z : Hilbert p) : Prop :=
  ∃ U V : Hilbert p, Z = U+V ∧ Slim h.entries_pos k d A U ∧ Glides hh h.entries_pos k d A V ∧
    ∀ n : ℕ, 16 ≤ n → NormLE p k (A * exp (-(d*n))) (U - expense ν p D O b f n)

omit [Nonempty B] in
theorem Priced.add (hx : Priced h hh D b k d A f Z) (hy : Priced h hh D b k d A' g Z')
    (hr : Reads D O b) (hk : 1 ≤ k) :
    Priced h hh D b k d (A+A') (f+g) (Z+Z') := by
  obtain ⟨U,V,rfl,hU,hV,hu⟩ := hx
  obtain ⟨U',V',rfl,hU',hV',hu'⟩ := hy
  refine ⟨U+U',V+V',add_add_add_comm ..,hU.add hk hU',hV.add hk hV',fun n hn => ?_⟩
  rw [expense_add hr,add_mul,add_sub_add_comm]
  exact lp_add hk (hu n hn) (hu' n hn)

omit [Nonempty B] in
theorem Priced.mono (hx : Priced h hh D b k d A f Z) (hd : d' ≤ d) (hA : A ≤ A') :
    Priced h hh D b k d' A' f Z := by
  obtain ⟨U,V,rfl,hU,hV,hu⟩ := hx
  refine ⟨U,V,rfl,hU.mono hd hA,hV.mono hd hA,fun n hn => ⟨(hu n hn).1,(hu n hn).2.trans ?_⟩⟩
  exact mul_le_mul hA (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd
    (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hU.nonneg.trans hA)

variable [Nonempty F] [Nonempty C] {R : Sensor C 0 L} {J : F → B → ℝ}

def observed (h : Reported ν p O κ δ) (P : Sensor F 0 L) (J : F → B → ℝ) (r : ℕ) :=
  h.vector (drop P O J (r+1+r) (Tier.corner P r))

def Journey (h : Reported ν p O κ δ) (hh : Homogeneous p) (D : Sensor X 0 L) (b : X → B)
    (k : ℕ) (d A : ℝ) (f : Payment X) (P : Sensor F 0 L) (R : Sensor C 0 L)
    (a : X → F) (c : X → C) (J : F → B → ℝ) (T : C → B → ℝ) : Prop :=
  Pays ν P R a c f ∧ ∃ Z, Priced h hh D b k d A f Z ∧
    Tendsto (fun r => observed h R T r - observed h P J r) atTop (𝓝 Z)

omit [Nonempty B] in
theorem Journey.add {Y : Type} [Fintype Y] [Nonempty Y] {S : Sensor Y 0 L}
    {e : X → Y} {H : Y → B → ℝ}
    (hx : Journey h hh D b k d A f P R a c J T) (hy : Journey h hh D b k d A' g R S c e T H)
    (hr : Reads D O b) (hk : 1 ≤ k) :
    Journey h hh D b k d (A+A') (f+g) P S a e J H := by
  obtain ⟨hf,U,hU,hu⟩ := hx
  obtain ⟨hg,V,hV,hv⟩ := hy
  refine ⟨hf.add hg,U+V,hU.add hV hr hk,(hu.add hv).congr fun n => ?_⟩
  exact sub_add_sub_cancel' ..

def direct (y z : B) : ℝ := if y = z then 1 else 0

theorem observed_self (h : Reported ν p O κ δ) (r : ℕ) :
    observed h O direct r = h.vector (Tier.corner O r) := by
  have hr := (Tier.corner_local h.positive h.one h.floor r).toLocal.mono (Nat.le_add_right (r+1) r)
  unfold observed direct
  rw [Tier.drop_self hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
