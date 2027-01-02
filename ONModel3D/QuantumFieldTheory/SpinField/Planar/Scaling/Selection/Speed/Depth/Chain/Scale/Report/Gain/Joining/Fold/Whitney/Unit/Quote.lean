module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator
import Mathlib.Tactic.Positivity

/-! An actual invoice bounds the divisor throughout the larger test disk. The scalar payment is independent of the jet degree and the detector depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Unit

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open Meet (PositiveScale depth window lower_depth)
open Relay.Positive (Range Estimate divisor cash)
open Asymptotics
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m s j k L n : ℕ} {ξ H M Z α a W : ℝ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {N : ℕ → ℕ} {P w : ℕ → ℝ} {d : ℕ → X} {x x' : X}
    {p : Read.Budget k}

def Quote (ν : State) (mark : Fin 2 → A → ℝ) (q : ℕ → ℤ → Letters A)
    (U : ℤ → Expansion ℕ A X) (l : Filter ℕ) (N : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ M ≥ (1:ℝ), ∀ k : ℕ, ∀ a > (0:ℝ), ∀ᶠ z in late l N,
    ∃ L ≥ 1, ∀ x, ‖x‖ ≤ 1 → ∀ n, Range m z.2 n →
      Estimate ν mark (q z.1 (-(z.2:ℤ))) U z.1 (-(z.2:ℤ)) x k z.2 L n a M

def cap (m : ℕ) (H M : ℝ) := max 1 (Expense.exponent H M 2 m)

theorem cap_pos (m : ℕ) (H M : ℝ) : 0 < cap m H M := zero_lt_one.trans_le (le_max_left ..)

section
local notation "u" => divisor mark U s (-(j:ℤ)) x n
local notation "b" => cash mark (q s (-(j:ℤ))) n
local notation "y" => ((0,n,0) : Signal.Mark)
local notation "Y" => Entry.thin m 16 j
local notation "v" => Profile.test U s (-(j:ℤ)) (Leaf.pair K Y mark y) x

theorem paid
    (h : Growth ν ξ H) (hM : 1 ≤ M) (hL : 1 ≤ L) (hj : 1 ≤ j)
    (hn : Range m j n) (hc : Consistent U s (-(j:ℤ)))
    (hq : ∀ S, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := S) = mean (q s (-(j:ℤ))) S)
    (he : Estimate ν mark (q s (-(j:ℤ))) U s (-(j:ℤ)) x k j L n α M) :
    v * (u*u) = 1 ∧
    testNorm k (Arm.test α k j) (u) ≤ 2*coeff 0 (u) ∧
    testNorm k (Arm.test α k j) (u) ≤ exp (cap m H M*j) := by
  have hv := Leaf.normalizer_square K Y mark U s _ x y
    ((Relay.Positive.measured_pair hc hq K Y mark y).trans_gt he.positive)
  rw [Relay.Positive.divisor_eq hc] at hv
  refine ⟨hv,?_,he.bound.trans ?_⟩
  · rw [Relay.Positive.divisor_zero hq]; exact he.bound
  have hp := Expense.inverse_bound h (zero_le_one.trans hM) (by norm_num : (0:ℝ) ≤ 2)
    hj hL he.distance hn.ceiling he.lower
  have hh := Real.sqrt_pos.mpr he.positive
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ hh).mpr (hp.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))) hh.le))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Unit
end
