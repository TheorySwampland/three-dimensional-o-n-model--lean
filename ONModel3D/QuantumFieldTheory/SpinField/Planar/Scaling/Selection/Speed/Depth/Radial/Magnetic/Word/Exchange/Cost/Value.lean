module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Square
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read both the scalar and the test norm of a normalization factor on its original lattice. Allow a larger comparison depth in the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost

open Critical Filter Real TreeJet WordJet PowerSeries
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open scoped Classical Topology

variable {ν : State} {α C M H X Z : ℝ} {ρ : Spacing}
    {j k m L R d D D' : ℕ}

open Finset Reference
open Survey (thickness Index referenceMass)
open Meet.Mixing (mean)
variable {A V : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g s J : ℕ} {n : ℤ} {x : V}
    {K : Channel (width m) A} {v : Letters A} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {U : ℤ → Expansion ℕ A V}
    {t : Rate k} {i : Index w}
local notation "Y" => Entry.thin m g j
local notation "S" => Survey.sites K Y w
local notation "base₀" => Profile.base (Profile.test U s n (Leaf.pair K Y mark (w.get i)))
local notation "cash" => referenceMass (K := K) (g := g) (H := thickness 4 j) mark w v i
local notation "a₀" => Leaf.normalizer K Y mark U s n x (w.get i)

theorem Rate.decrease (ha : 0 < α) (k : ℕ) (hj : j ≤ J) :
    Arm.test α k J ≤ Arm.test α k j :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hj) (by
    exact neg_nonpos.mpr (div_nonneg ha.le (by positivity))))

structure Value (t : Rate k) (J : ℕ) (Z base₁ cash₁ : ℝ) (a : Direction) : Prop where
  positive : 0 < base₁
  start : coeff 0 a = (√cash₁)⁻¹
  size : testNorm k (t.r J) a ≤ 2*(√cash₁)⁻¹
  raw : testNorm k (t.r J) a * Z ≤ t.M J
  small : testNorm k (t.r J) a ≤ t.M J

theorem value_of {u : Direction} {a b : ℝ}
    (ha : Growth ν α C) (hM : 0 ≤ M) (hZ : 1 ≤ Z) (hL : 1 ≤ L)
    (hc : Expense.exponent C M (2*Z) m ≤ t.cap)
    (hj : j ≤ J) (hj' : 1 ≤ j) (hd : 0 < d) (hu : d ≤ width m * width m^j)
    (hp : leg ν (d*width L) ≤ M*√b*leg ν L)
    (h₀ : a = b) (hzero : coeff 0 u = (√b)⁻¹)
    (hz : testNorm k (t.r j) u ≤ 2*(√b)⁻¹) :
    Value t J Z a b u := by
  have h₁ := leg_pos ha.free (d * width L)
  have h₂ := leg_pos ha.free L
  have h₃ := pos_of_mul_pos_right (pos_of_mul_pos_left (h₁.trans_le hp) h₂.le) hM
  have h₄ : 0 < b := Real.sqrt_pos.mp h₃
  have hZ' := zero_le_one.trans hZ
  have hh := Expense.inverse_bound ha hM (by positivity : 0 ≤ 2*Z)
    hj' hL hd hu hp
  have he' : 2*Z ≤ t.M J * √b := hh.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul hc (Nat.cast_le.mpr hj)
      (Nat.cast_nonneg _) t.cap_pos.le)) h₃.le)
  have ht := Exchange.reduce (exp_pos _).le (Rate.decrease t.positive k hj) k u
  have hx : testNorm k (t.r J) u ≤ 2*(√b)⁻¹ := ht.trans hz
  have hy : testNorm k (t.r J) u * Z ≤ t.M J := by
    refine (mul_le_mul_of_nonneg_right hx hZ').trans ?_
    rw [mul_right_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ h₃).mpr he'
  exact ⟨h₀.trans_gt h₄,hzero,hx,hy,
    (le_mul_of_one_le_right (apply_nonneg ..) hZ).trans hy⟩

set_option maxHeartbeats 1200000 in
theorem value (ha : Growth ν α C) (hM : 0 ≤ M) (hZ : 1 ≤ Z) (hL : 1 ≤ L)
    (hc : Expense.exponent C M (2*Z) m ≤ t.cap)
    (hj : j ≤ J) (h : Expense.Record K g j w)
    (hv : Consistent U s n) (he : Profile.base ∘ Profile.test U s n («S» := S) = mean v S)
    (hp : leg ν ((w.get i).2.1*width L) ≤ M*√cash*leg ν L)
    (hz : testNorm k (t.r j) a₀ ≤ 2*(√base₀)⁻¹) :
    Value t J Z base₀ cash a₀ := by
  have h₀ : base₀ = cash := by
    rw [Leaf.pair_reference K Y mark w hv i]
    exact congrFun he _
  rw [h₀] at hz
  exact value_of ha hM hZ hL hc hj (by have := h.large'; omega)
    (h.distance i) (h.upper i) hp h₀ (Leaf.normalizer_index K Y mark x w hv he i) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
