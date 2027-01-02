module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Predict both colors of the normalized magnetic mark with the same inverse reference, preserving the ratio of the physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical hiding halfTurn
open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Relay.Layout (Placed domain)
open Expense (Price Colored Commutes action)
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {m L N j d a k B : ℕ} {K : Channel (width m) A}
    {p : Site} {ε γ η M Z : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {w : Price ν m ε} {hc : Meet.Mixing.Interior K}

open Relay.Positive (Estimate divisor)

section

open Expense (inverse_bound exponent)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A} {s t n : ℕ} {θ : ℝ}
    {mark : Fin 2 → A → ℝ}

omit [MeasurableSingletonClass A] in
theorem divisor_bound (w : Price ν m ε) (hj : 1 ≤ j) (hL : 1 ≤ L)
    (hM : 0 ≤ M) (hd : n ≤ width m * width m^j)
    (h : Estimate ν mark q U s (-(t:ℤ)) x k t L n θ M) :
    testNorm k (Arm.test θ k t) (divisor mark U s (-(t:ℤ)) x n) ≤
      exp (exponent w.C M 2 m * j) := by
  have ha := inverse_bound w.growth hM zero_le_two hj hL h.distance hd h.lower
  exact h.bound.trans ((mul_inv_le_iff₀ (Real.sqrt_pos.mpr h.positive)).mpr ha)

theorem unit_price {u v b c d t Z M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b)
    (hc : 0 < c) (ht : 0 < t) (hM : 0 ≤ M)
    (hp : u*b ≤ Z*d) (hr : c ≤ M*t*b) (hq : v ≤ 2*t⁻¹) :
    v*u ≤ (2*M)*Z*(d/c) := by
  have ht' : v*t ≤ 2 := (mul_le_mul_of_nonneg_right hq ht.le).trans_eq
    (by rw [mul_assoc,inv_mul_cancel₀ ht.ne',mul_one])
  rw [← mul_div_assoc,le_div_iff₀ hc]
  calc
    v*u*c ≤ v*u*(M*t*b) := mul_le_mul_of_nonneg_left hr (mul_nonneg hv hu)
    _ = (v*t)*M*(u*b) := by ring
    _ ≤ 2*M*(u*b) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hM)
      (mul_nonneg hu hb.le)
    _ ≤ 2*M*(Z*d) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

omit [MeasurableSingletonClass A] in
theorem divisor_price (w : Price ν m ε) (hM : 0 ≤ M)
    (h : Estimate ν mark q U s (-(t:ℤ)) x k t L n θ M)
    {u : Direction} (hu : testNorm k (Arm.test θ k t) u * leg ν L ≤
      Z * leg ν (d*width L)) :
    testNorm k (Arm.test θ k t) (divisor mark U s (-(t:ℤ)) x n * u) ≤
      2*M*Z*(leg ν (width L*d)/leg ν (width L*n)) := by
  rw [Nat.mul_comm (width L) d,Nat.mul_comm (width L) n]
  exact (map_mul_le_mul _ _ _).trans (unit_price (apply_nonneg ..) (apply_nonneg ..)
    (leg_pos w.growth.free _) (leg_pos w.growth.free _) (Real.sqrt_pos.mpr h.positive)
    hM hu h.lower h.bound)

end

section

open Expense (exponent)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A} {s t n : ℕ} {θ : ℝ}
    {mark : Fin 2 → A → ℝ}

def fee (w : Price ν m ε) (M : ℝ) := 10 + exponent w.C M 2 m

theorem fee_positive (w : Price ν m ε) (hM : 0 ≤ M) : 0 < fee w M :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (Expense.exponent_nonneg w.growth.constant_pos.le hM zero_le_two m)

theorem colored_mul {I : Type} {e : Group3 → Equiv.Perm I} {u : Fin 2 → I → Direction}
    (hu : Colored e k u) (b : Direction) : Colored e k (fun i z => b*u i z) := by
  intro g hg i z
  rw [mul_left_comm (C _)]
  exact Expense.Same.mul (fun _ _ => rfl) (hu g hg i z)

variable [Nonempty A]
set_option maxHeartbeats 2200000 in
theorem Stage.magnetic (a₀ : Stage w hc β N j k L B (Arm.test θ k t) η Q)
    (h : Placed m N j d p) (hp : p ∈ domain m j)
    (hM : 0 ≤ M) (hd : n ≤ width m * width m^j)
    (hf : Expense.Marked β mark) (hZ : 0 ≤ Z) (hm : ∀ i x, |mark i x| ≤ Z)
    (hl : Late w N j Z) (ha : Estimate ν mark q U s (-(t:ℤ)) x k t L n θ M) :
    ∃ u : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k u ∧
      (∀ i, Prediction Q k (Arm.test θ k t) ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        (fun y => Exchange.Lift.read mark (divisor mark U s (-(t:ℤ)) x n) i (y ⟨p,hp⟩))
        (u i) (exp (fee w M * j)) (η*exp (fee w M * j))) ∧
      ∀ i z, testNorm k (Arm.test θ k t) (u i z) ≤
        2*M*exp (3*ε*j)*(leg ν (width L*d)/leg ν (width L*n)) := by
  have hb (i z) : testNorm k (Arm.test θ k t) (C (mark i z)) ≤ Z := by
    have he := test_scale k (Arm.test θ k t) (mark i z) 1
    rw [test_one,mul_one,mul_one] at he
    exact he.trans_le (hm i z)
  obtain ⟨u,hu,hg,hw⟩ := a₀.forecast h hp hl (hf.source k) hZ hb
  let b := divisor mark U s (-(t:ℤ)) x n
  refine ⟨fun i z => b*u i z,colored_mul hu b,?_,fun i z => divisor_price w hM ha (hw i z)⟩
  intro i
  have he : (fun y : ↥(domain m j) → A => Exchange.Lift.read mark b i (y ⟨p,hp⟩)) =
      (fun _ => b) * (fun y => C (mark i (y ⟨p,hp⟩))) := by
    funext y
    exact mul_comm _ _
  have hi : testNorm k (Arm.test θ k t) b * exp (10*j) ≤ exp (fee w M * j) :=
    (mul_le_mul_of_nonneg_right (divisor_bound w h.positive a₀.level hM hd ha)
      (exp_pos _).le).trans_eq (by rw [← exp_add,fee,add_mul,add_comm])
  rw [he]
  refine ((hg i).scale b).mono (Set.Subset.refl _) hi ?_
  rw [mul_left_comm _ η]
  exact mul_le_mul_of_nonneg_left hi a₀.tolerance

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
