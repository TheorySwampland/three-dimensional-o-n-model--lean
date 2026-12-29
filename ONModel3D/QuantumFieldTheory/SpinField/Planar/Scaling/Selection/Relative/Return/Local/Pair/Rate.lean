module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile
import Mathlib.Tactic.Positivity

/-! Arbitrary powers of the separation absorb the norm of the
one-step inverse on every fixed stationary algebra. The geometric
ratio may be prescribed before the separation is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing inducedGroup inducedSpace inducedComplete)
open Module MvPowerSeries Finset
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d) (w : Level s he e)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v d) (EnergyIndex v e) B

private theorem lattice_lower {u : Site} (hu : u ≠ 0)
    {b : ℕ} (hb : 0 < b) (n k : ℕ) :
    ((b:ℝ)^k)^n ≤ (1+‖b^n • u‖)^k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hp : 1 ≤ ‖u‖ := by
    refine le_trans ?_ (norm_le_pi_norm u i)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (show u i ≠ 0 from hi)
  rw [pow_right_comm,norm_site_smul (pow_pos hb n),Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((le_mul_of_one_le_right (by positivity) hp).trans (le_add_of_nonneg_left zero_le_one)) k

theorem rate {ρ : ℝ} (hρ : 0 < ρ) :
    let _ := Letter.Scalar.finite_ring a.drift M
    let _ := inducedGroup Table
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Site, u ≠ 0 → ∀ n : ℕ,
      dist (atDepth z w a M u n) (atDepth z w a M u (n+1)) ≤ C * ρ^n := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  let _ := inducedSpace Table
  let P := normalize z w a M
  let D := ‖(LinearMap.toContinuousLinearMap P)‖
  have hD : 0 ≤ D := norm_nonneg _
  have hp (n : ℕ) (H : Table) : ‖(P^n) H‖ ≤ D^n * ‖H‖ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,pow_succ' D,mul_assoc]
      exact ((LinearMap.toContinuousLinearMap P).le_opNorm _).trans (mul_le_mul_of_nonneg_left ih hD)
  have hw : 1 < (width m:ℝ) := one_lt_two.trans v.wide
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D/ρ) hw
  have hpow : D ≤ ρ * (width m:ℝ)^k := (div_lt_iff₀' hρ).mp hk |>.le
  have hb : 0 < width m := Nat.cast_pos.mp (zero_lt_one.trans hw)
  obtain ⟨C,hC,hE⟩ := error_cost z w a M k
  refine ⟨C * ρ,mul_nonneg hC hρ.le,fun u hu n => ?_⟩
  rw [dist_comm,dist_eq_norm,increment]
  let x := (width m)^(n+1) • u
  let E := error z w a M x
  calc
    _ ≤ D^(n+1) * ‖E‖ := hp _ _
    _ ≤ (ρ * (width m:ℝ)^k)^(n+1) * ‖E‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD hpow _) (norm_nonneg _)
    _ ≤ ρ^(n+1) * C := by
      rw [mul_pow,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ.le _)
      exact (mul_le_mul_of_nonneg_right (lattice_lower hu hb _ k) (norm_nonneg E)).trans (hE x)
    _ = C * ρ * ρ^n := by rw [pow_succ',mul_comm _ C,← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
