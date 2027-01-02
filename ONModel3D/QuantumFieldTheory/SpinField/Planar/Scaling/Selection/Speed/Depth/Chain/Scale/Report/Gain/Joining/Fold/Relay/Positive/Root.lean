module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At polynomial and exponential separations the same two-ring
estimate controls the inverse root at the prescribed smaller radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Distance

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j k n L : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {U : ℤ → Reference.Expansion ℕ A X} {x : X}
    {β : Group3 →* Equiv.Perm A} {M D α : ℝ} {ν : State}
    {mark : Fin 2 → A → ℝ} {q : Letters A}

local notation "t" => (-(j:ℤ))
local notation "S" => box (extentBox m j)
local notation "g" => Profile.test U s t (Lag.pairTest mark n)
local notation "r" => Leaf.rootRate k α / 10

set_option maxHeartbeats 1700000 in
theorem price (a : Distance m j n) {v : Expense.Price ν m r}
    (hd : Expense.Deep v hc β U 1 k 1 M D s j)
    (hM : 1 ≤ M) (hD : 1 ≤ D) (hm : ∀ i z, |mark i z| ≤ D)
    (hf : Expense.Marked β mark)
    (hb : Baseline U s t) (hu : Consistent U s t)
    (he : ∀ T, Profile.base ∘ Profile.test U s t («S» := T) = mean q T)
    (hL : 1 ≤ L) (P : Sensor A 0 L)
    (hp : Chain.Scale.Report.Gain.Carrier.Spin.Covariant β (reader P))
    (hq : (reader P).draw ν = q) (hx : ‖x‖ ≤ 1)
    (hs : Equator.Window.Ramp.Budget.Plan.Scale.leg ν (n*width L) ≤
      M*√(cash mark q n)*Equator.Window.Ramp.Budget.Plan.Scale.leg ν L)
    (hr : ∀ z : Direction, coeff 0 z = 1 → testNorm k 1 z ≤ 1*exp (Leaf.rootRate k α*j) →
      testNorm k (Arm.test α k j) (referenceRoot z)⁻¹ ≤ 2) :
    Estimate ν mark q U s t x k j L n α M := by
  have hpos := pos_of_mul_pos_right (pos_of_mul_pos_left
    ((leg_pos v.growth.free _).trans_le hs) (leg_pos v.growth.free L).le) (zero_le_one.trans hM)
  have hc₀ := Real.sqrt_pos.mp hpos
  have hg : Profile.base g = cash mark q n := congrFun (he _) _
  obtain ⟨ht,h₁,h₂,ha,hy⟩ := hd
  have hs' := ha hb x hx L hL P hp (Expense.table_measured hb x (he S) hq)
  have hn : 0 < n := by have := a.positive; omega
  have h₃ := Expense.inverse_bound v.growth (zero_le_one.trans hM) (zero_le_one.trans hD)
    a.first.positive hL hn a.upper hs
  have h₄ := Expense.exponent_nonneg v.growth.constant_pos.le (zero_le_one.trans hM)
    (zero_le_one.trans hD) m
  have h₅ := (hy x hx).price hb a.first.positive _ (a.sensed hc) (by decide : 1 ≤ 2*1+1)
  have hh := a.bound h₁ (one_le_exp_iff.mpr (mul_nonneg h₄ (Nat.cast_nonneg _)))
    hpos hD hm h₃ (fun u => hs'.refined ht hf hD hm u (a.compare v hM h₂ hs)) h₅
  have he' : testNorm k 1 (Profile.unitSeries g x) ≤ 1*exp (Leaf.rootRate k α*j) := by
    rw [Profile.unitSeries,hg,ite_eq_right hc₀.ne',a.pair hb hu x mark,one_mul]
    rw [Real.sq_sqrt hc₀.le,← exp_natCast_mul] at hh
    convert hh using 1
    push_cast
    congr 1
    ring
  have h := hr _ (Profile.unit_zero (Profile.test_graded U s t _) x) he'
  refine ⟨hn,hc₀,hs,?_⟩
  rw [divisor,Lag.reciprocal,test_scale,hg,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Distance
