module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the actual free charges to the original leg ratio, paying for the inverse cube of the separation on both sides of the polynomial cutoff. -/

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

variable {c P n D : ℕ} {τ H R G ρ h : ℝ} {w₀ : Price ν m ρ}

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A} {s : ℕ} {θ : ℝ}
    {mark : Fin 2 → A → ℝ}

omit [MeasurableSingletonClass A] in
theorem point_price (w : Price ν m ρ) (hM : 0 ≤ M) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (ha : Estimate ν mark q U s (-(j:ℤ)) x k j L n θ M) :
    testNorm k (Arm.test θ k j) (divisor mark U s (-(j:ℤ)) x n) ≤
      2*M*(w.C*(3*d))*(leg ν (width L*d)/leg ν (width L*n)) := by
  have h₁ : L ≤ width L*d := (show L ≤ width L by unfold width; omega).trans
    (Nat.le_mul_of_pos_right _ hd)
  have h₂ : ((width L*d:ℕ):ℝ) ≤ 3*d*L := by
    exact_mod_cast (show width L*d ≤ 3*d*L by
      rw [mul_right_comm 3 d L]
      exact Nat.mul_le_mul_right _ (by unfold width; omega))
  have h₃ := Expense.compare w.growth hL h₁ h₂
  rw [Nat.mul_comm (width L) n,← mul_one (testNorm k (Arm.test θ k j) (divisor mark U s (-(j:ℤ)) x n))]
  exact unit_price zero_le_one (apply_nonneg ..) (leg_pos w.growth.free _)
    (leg_pos w.growth.free _) (Real.sqrt_pos.mpr ha.positive) hM
    (by rw [one_mul]; exact h₃) ha.lower ha.bound

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 1500000 in
theorem Paid.short (a₀ : Paid w₀ c P j M Z H R τ ε G)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (ha : Estimate ν mark q U s (-(j:ℤ)) x k j L n θ M)
    (he : d = 64*j^P) (hh : 0 < h) (hu : h ≤ (j:ℝ)^P) :
    3*(Z*testNorm k (Arm.test θ k j) (divisor mark U s (-(j:ℤ)) x n)*(6*exp (τ*j))) ≤
      exp (ε*j)*(leg ν (width L*d)/leg ν (width L*n))*(h^3)⁻¹ := by
  let Y := leg ν (width L*d)/leg ν (width L*n)
  have hY : 0 ≤ Y := div_nonneg (leg_pos w₀.growth.free _).le (leg_pos w₀.growth.free _).le
  have hC := w₀.growth.constant_pos
  have he' : (d:ℝ) = 64*(j:ℝ)^P := by exact_mod_cast he
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hh 3)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (point_price w₀ hM hL hd ha) hZ)
      (by positivity : (0:ℝ) ≤ 6*exp (τ*j))) (by norm_num : (0:ℝ) ≤ 3))
      (pow_le_pow_left₀ hh.le hu 3) (by positivity) ?_).trans ?_
  · change 0 ≤ 3*(Z*(2*M*(w₀.C*(3*d))*Y)*(6*exp (τ*j)))
    positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a₀.polynomial hY)
  rw [he',Nat.mul_comm 4 P,pow_mul]
  ring

end

theorem inverse_cube (hh : 0 < h) (hd : 1 ≤ D) (hl : h ≤ 8*(D:ℝ)) (W : ℝ) (hw : 0 ≤ W) :
    W*((D:ℝ)^3)⁻¹ ≤ 8^3*(W*(h^3)⁻¹) := by
  rw [← div_eq_mul_inv,← div_eq_mul_inv,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd) 3) (pow_pos hh 3),
    mul_comm ((8:ℝ)^3),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hl _) hw

theorem ratio (w : Price ν m ρ) (L n : ℕ) (hd : 1 ≤ D) (h₁ : D ≤ d) (h₂ : d ≤ 1024*D) :
    leg ν (width L*D)/leg ν (width L*n) ≤
      w.C*1024*(leg ν (width L*d)/leg ν (width L*n)) := by
  have ht : ((width L*d:ℕ):ℝ) ≤ 1024*((width L*D:ℕ):ℝ) := by
    exact_mod_cast (show width L*d ≤ 1024*(width L*D) by
      rw [mul_left_comm 1024]
      exact Nat.mul_le_mul_left _ h₂)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Expense.compare w.growth
    (Nat.mul_pos (Block.width_pos _) hd) (Nat.mul_le_mul_left _ h₁) ht)
    (leg_pos w.growth.free _).le

set_option maxHeartbeats 1500000 in
theorem Paid.long (a₀ : Paid w₀ c P j M Z H R τ ε G)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (L n : ℕ) (hd : 1 ≤ D)
    (h₁ : D ≤ d) (h₂ : d ≤ 1024*D) (hh : 0 < h) (hl : h ≤ 8*(D:ℝ))
    (hu : h ≤ ((width m * width m^j:ℕ):ℝ)) :
    3*(2*M*exp (3*ρ*((c*j:ℕ):ℝ))*(leg ν (width L*D)/leg ν (width L*n))*
      (R*(exp (ε/4*j)*((D:ℝ)^3)⁻¹)+exp (-(((c*j:ℕ):ℝ)^2))*exp (H*j))) ≤
      exp (ε*j)*(leg ν (width L*d)/leg ν (width L*n))*(h^3)⁻¹ := by
  let Y := leg ν (width L*d)/leg ν (width L*n)
  have hY : 0 ≤ Y := div_nonneg (leg_pos w₀.growth.free _).le (leg_pos w₀.growth.free _).le
  have hC := w₀.growth.constant_pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (ratio w₀ L n hd h₁ h₂) (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left (inverse_cube hh hd hl _ (exp_pos _).le) hR)
      (a₀.residual h hh hu)) (by positivity) ?_) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  · change 0 ≤ 2*M*exp _*(w₀.C*1024*Y)
    positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a₀.distant hY) (by positivity : 0 ≤ (h^3)⁻¹))
  rw [Nat.cast_mul,← mul_assoc (3*ρ),add_mul (3*ρ*c),exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
