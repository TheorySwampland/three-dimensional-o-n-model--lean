module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the starting depth once for all intermediate rings. The magnetic cost has an arbitrarily small exponent and the absolute error has arbitrary exponential precision. -/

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

open Filter Real
open scoped Topology

theorem polynomial {a : ℝ} (ha : 0 < a) (z : ℝ) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, z * (j:ℝ)^n ≤ exp (a*j) := by
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one n (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).const_mul z
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds one_pos)] with j hj
  rw [← div_le_one (exp_pos _),div_eq_mul_inv,← exp_neg,← neg_mul,mul_comm (-a),
    exp_natCast_mul,mul_assoc]
  exact (show z * _ < (1:ℝ) from hj).le

def Price.Late (w : Price ν m ε) (j : ℕ) (Z : ℝ) :=
  Z * w.start j * exp ε ≤ exp (ε*j) ∧ Z ≤ exp j

theorem Price.late (w : Price ν m ε) (Z : ℝ) : ∀ᶠ j in atTop, w.Late j Z := by
  let c := Z * 3 * w.C * 3 * width m * 32 * w.step * exp ε
  filter_upwards [eventually_ge_atTop 1,polynomial w.positive c 4,polynomial one_pos Z 0]
    with j hj h₁ h₂
  refine ⟨le_trans (le_of_eq ?_) h₁,by simpa using h₂⟩
  rw [Price.start,thickness,max_eq_right hj]
  unfold c
  push_cast
  ring

theorem Price.Late.allowance (ht : w.Late j Z) (hz : 0 ≤ Z) (h : Position m j d p)
    (hn : w.step^n ≤ d) :
    Z * w.start j * exp (ε*w.q)^n ≤ exp (2*ε*j) ∧
    ceiling n Z ≤ exp (10*j) := by
  have he : w.q * n ≤ j+1 := h.mass hn
  have hp : (w.q:ℝ)*n ≤ (j:ℝ)+1 := by exact_mod_cast he
  have hq : 1 ≤ w.q := by
    by_contra! h'
    have hv := w.jump
    rw [show w.q = 0 by omega,pow_zero] at hv
    omega
  have h₀ := (Nat.le_mul_of_pos_left n hq).trans he
  have h₁ := h.positive
  have h₂ : (1:ℝ) ≤ j := Nat.one_le_cast.mpr h₁
  have h₃ : (n:ℝ) + 1 ≤ j+2 := by exact_mod_cast (by omega : n+1 ≤ j+2)
  have h₄ := w.start_pos j
  constructor
  · have hx : exp (ε*w.q)^n ≤ exp ε * exp (ε*j) := by
      rw [← exp_natCast_mul,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hp w.positive.le]
    refine (mul_le_mul_of_nonneg_left hx (mul_nonneg hz h₄.le)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht.1 (exp_pos _).le).trans_eq (by
      rw [← exp_add]; congr 1; ring)
  have hx : (3:ℝ)^(n+1) ≤ exp 3 ^ (n+1) :=
    pow_le_pow_left₀ (by norm_num) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) _
  refine (mul_le_mul hx ht.2 hz (by positivity)).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith only [h₂,h₃]

theorem Stage.forecast {D : ℝ} (a : Stage w hc β j k L γ (exp (-(D+10)*j)) Q)
    (ht : w.Late j Z) (h : Position m j d p) (hp : Input hc β j p P e)
    (hf : Colored e k f) (hz : 0 ≤ Z) (hb : ∀ i x, testNorm k γ (f i x) ≤ Z) :
    ∃ u : Fin 2 → Report A m j d p → Direction,
      Forecast h hc β Q k γ (exp (-D*j)) P f u
        (exp (2*ε*j) * leg ν (d*width L) / leg ν L) 1 := by
  obtain ⟨n,hn,u,hu,hh⟩ := a.path h hp hf hz hb
  obtain ⟨h₁,h₂⟩ := ht.allowance hz h hn
  have he : exp (-(D+10)*j) * ceiling n Z ≤ exp (-D*j) * 1 := by
    refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans_eq ?_
    rw [mul_one,← exp_add]; congr 1; ring
  refine ⟨u,hu.colored,fun i o => (le_div_iff₀ (leg_pos w.growth.free L)).mpr
    ((hh i o).trans (mul_le_mul_of_nonneg_right h₁ (leg_pos w.growth.free _).le)),
    ?_,fun i => (hu.own i).trans he⟩
  intro J _ V hv i
  exact (hu.away hv i).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
