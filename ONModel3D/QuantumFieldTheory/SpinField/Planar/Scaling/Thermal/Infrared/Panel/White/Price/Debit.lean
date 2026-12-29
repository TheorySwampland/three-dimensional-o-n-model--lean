module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Kernel.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The deletion expense for a single active parent in a realized plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

def debitConstant (K : ℝ) : ℝ :=
  K^2 * t.C^4 * (2:ℝ)^(3/2-2*t.α) * (32:ℝ)^(3/2-2*t.α)

def debitFactor (K : ℝ) (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) : ℝ :=
  t.debitConstant K *
    N^(Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 4*t.σ) *
    (1 + ∑ q ∈ S.erase p,
      Price.kernel (N^(t.height (i+1))) (3/2-2*t.α) (cell t.r p.1) (cell t.r q.1))

def debit (K : ℝ) (ω : t.Ω U) (i : ℕ) (a : ↥(t.B U)) (z : t.Stops U) : ℝ :=
  if a ∈ t.active ω i z then
    9 * ∑ S ∈ (Record.inside t (location t.r ω a) i (t.prior ω z i)).powerset.erase ∅,
      ∏ p ∈ S, t.debitFactor K i S p
  else 0

theorem debitFactor_nonneg (K : ℝ) (i : ℕ) (S : Finset (Site × ℕ)) (p : Site × ℕ) :
    0 ≤ t.debitFactor K i S p := by
  have hN := t.size.base.le
  have hs : 0 ≤ ∑ q ∈ S.erase p,
      Price.kernel (N^(t.height (i+1))) (3/2-2*t.α) (cell t.r p.1) (cell t.r q.1) :=
    sum_nonneg fun _ _ => Price.kernel_nonneg (Real.rpow_nonneg hN _) _ _ _
  unfold debitFactor debitConstant
  positivity

theorem debit_nonneg (K : ℝ) (ω : t.Ω U) (i : ℕ) (a : ↥(t.B U)) (z : t.Stops U) :
    0 ≤ t.debit K ω i a z := by
  unfold debit
  split
  · exact mul_nonneg (by norm_num) (sum_nonneg fun S _ =>
      prod_nonneg fun p _ => t.debitFactor_nonneg K i S p)
  · exact le_rfl

theorem debit_active (K : ℝ) (ω : t.Ω U) {i : ℕ} {a : ↥(t.B U)} {z : t.Stops U}
    (ha : a ∈ t.active ω i z) :
    t.debit K ω i a z =
      9 * ∑ S ∈ (Record.inside t (location t.r ω a) i (t.prior ω z i)).powerset.erase ∅,
        ∏ p ∈ S, t.debitFactor K i S p :=
  ite_eq_left ha

theorem theta_le_one : t.θ ≤ 1 := by
  rw [θ, omega, ← Real.rpow_zero N]
  exact Real.rpow_le_rpow_of_exponent_le t.size.one
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.resolution.reserve.le) (by norm_num))

theorem fresh_le_debitFactor (ω : t.Ω U) {i : ℕ} {S : Finset (Site × ℕ)} {p : Site × ℕ}
    (hi₀ : 0 < i) (hi : i < t.f) (hp : p ∈ S) (hp' : p.2 < i) (hpos : 1 ≤ t.freshRadius i S p)
    (hselected : ∀ q ∈ S, ∃ b ∈ t.selected ω, location t.r ω b = q.1) (K : ℝ) :
    (t.θ * (K * leg ν (t.freshRadius i S p) / leg ν (t.length p.2)))^2 ≤ t.debitFactor K i S p := by
  have h := t.fresh_price ω hi₀ hi hp hp' hpos hselected K
  have he : t.θ^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ t.theta_pos.le t.theta_le_one 2
  refine h.trans ?_
  calc
    _ = t.θ ^ 2 * t.debitFactor K i S p := by unfold debitFactor debitConstant; ring
    _ ≤ _ := mul_le_of_le_one_left (t.debitFactor_nonneg K i S p) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
