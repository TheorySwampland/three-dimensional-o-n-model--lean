module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a spatial rate for the unit translation primitives before taking the physical panel large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Finset Reference
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Real (exp exp_pos)
open scoped Classical Topology

variable {m k N n s d : ℕ} {e c C D ρ R : ℝ} {P : Precision}

def charge (d : ℕ) := 24*(d+2)+13

def input (d k : ℕ) := (jetReserve (charge d) d+1) * Fibre.order (d+1) k

theorem price_path (hp : 0 < ρ) (hn : Within P N)
    (h₁ : exp (ρ*N) ≤ P.H) (h₂ : 2*(1-exp (-ρ))⁻¹ ≤ P.H) (i : ℕ) :
    pathCost ρ N (P.H^i) ≤ P.H^(i+6) := by
  have h₀ : 0 < 1-exp (-ρ) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith only [hp]))
  have h₃ : 2 ≤ P.H := le_trans (by norm_num) P.large
  have h₄ : (N:ℝ) ≤ P.H := (Nat.cast_le.mpr (Nat.le_succ _)).trans hn.length
  have h₅ := P.pos
  refine le_trans (b := P.H*(P.H*(P.H*P.H*(P.H*P.H*P.H^i)))) ?_ (le_of_eq (by ring))
  exact mul_le_mul hn.volume (mul_le_mul h₄
    (mul_le_mul (mul_le_mul h₂ h₁ (exp_pos _).le h₅.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul h₃ h₁ (exp_pos _).le h₅.le)
        (P.pow_pos _).le) (by positivity) (by positivity)) (by positivity) h₅.le)
    (by positivity) h₅.le

theorem price_error (d : ℕ) {x : ℝ} (hx : 256 ≤ x) :
    (jetPrecision (charge d) d hx).err (charge d) ≤ exp (-x) := by
  change exp x ^ charge d * exp (-((jetReserve (charge d) d:ℝ)*x)) ≤ _
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have h : charge d+1 ≤ jetReserve (charge d) d := by
    unfold jetReserve
    have h' : 1 ≤ charge d := by unfold charge; omega
    have := Nat.le_mul_of_pos_right (3*charge d) (by omega : 0 < d+2)
    omega
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : ((charge d+1:ℕ):ℝ) ≤ _)
    (by linarith only [hx] : 0 ≤ x)
  push_cast at hm
  linarith only [hm]

theorem size (hR : 1 ≤ R) (n : ℕ) (hn : 0 < n) :
    ∃ ρ > (0:ℝ), ∀ᶠ N : ℕ in atTop, 16 ≤ N/n ∧ R*(ρ*N) ≤ (N/n:ℕ) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  let ρ := (R*(2*(n:ℝ)))⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [eventually_ge_atTop (16*n)] with N hN
  have hs := (Nat.le_div_iff_mul_le hn).mpr hN
  have hw : N ≤ 2*n*(N/n) := by
    have ht := Nat.mod_add_div N n
    have hr := Nat.mod_lt N hn
    have := Nat.le_mul_of_pos_right n (by omega : 0 < N/n)
    rw [mul_assoc]
    omega
  refine ⟨hs,?_⟩
  have hw' : (N:ℝ) ≤ 2*n*((N/n:ℕ):ℝ) := by exact_mod_cast hw
  unfold ρ
  field_simp
  linarith only [hw']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
