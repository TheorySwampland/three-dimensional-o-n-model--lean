module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimate the primitive of the finite comparison and pay a single extra inverse power of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology
open Recovery.Layer.Band.Tree (combine le_combine)
open Meet.Taylor (loss)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update

variable {P : Precision} {s N n I k m a B t j u len card l : ℕ}
    {x y e R d D c C T W σ M L κ b c' C' : ℝ}

theorem Precision.forward_cost (P : Precision) (hσ : 0 < σ) (hD : D ≤ P.H)
    (hN : Within P N) (hs : s ≤ N) (hw : exp (σ*N) ≤ P.H)
    (hi : 2*(1-exp (-σ))⁻¹ ≤ P.H) (hv : exp σ*(1-exp (-(σ/2)))⁻¹ ≤ P.H)
    (hB : 24*(t+2)+61+len ≤ B) :
    forwardCost P t len s N σ D ≤ P.H^B := by
  have h₁ : 0 < 1-exp (-σ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hσ]))
  have h₀ : 0 < 1-exp (-(σ/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hσ]))
  have hu := P.pos
  have h₂ : 2 ≤ P.H := le_trans (by norm_num) P.large
  have hn : (N:ℝ) ≤ P.H := (Nat.cast_le.mpr (Nat.le_succ N)).trans hN.length
  have h₃ (i : ℕ) : pathCost σ N (P.H^i) ≤ P.H^(i+6) := by
    refine le_trans (b := P.H*(P.H*(P.H*P.H*(P.H*P.H*P.H^i)))) ?_ (le_of_eq (by ring))
    exact mul_le_mul hN.volume (mul_le_mul hn
      (mul_le_mul (mul_le_mul hi hw (Real.exp_pos _).le hu.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul h₂ hw (Real.exp_pos _).le hu.le)
          (P.pow_pos _).le) (by positivity) (by positivity)) (by positivity) hu.le)
      (by positivity) hu.le
  have h₄ : 2*exp (σ*s)*P.H^3 ≤ P.H^5 := by
    have hz := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hσ.le)).trans hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h₂ hz (Real.exp_pos _).le hu.le)
      (P.pow_pos 3).le).trans_eq (by ring)
  have h₅ : 2*D ≤ P.H^2 :=
    (mul_le_mul_of_nonneg_left hD zero_le_two).trans
      (by simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1)
  have hz := P.plus (P.plus h₄ (h₃ (24*(t+2)+51+len))) h₅
  rw [forwardCost,mul_assoc _ (exp σ)]
  have ha := mul_le_mul hz hv (by positivity) (P.pow_pos _).le
  rw [← pow_succ] at ha
  exact (mul_le_mul_of_nonneg_left ha zero_le_two).trans
    ((P.increase (by norm_num) _).trans (P.pow_mono (by omega)))

theorem jetPrecision_price (hx : 256 ≤ x) (hB : 1 ≤ B)
    (hT : T ≤ (jetPrecision B t hx).H^B) (hM : 2*M ≤ exp x) (u : ℕ) :
    T + 2*(M*jetScale B x^(-(u:ℝ))) ≤ jetScale B x^(-((u+1:ℕ):ℝ)) := by
  let P := jetPrecision B t hx
  have h₁ : 2*M ≤ P.H^1 := by rw [pow_one]; exact hM
  have h₂ : P.H^B+2*M ≤ P.H^(B+1) := by
    simpa only [max_eq_left hB] using P.plus (le_refl (P.H^B)) h₁
  have h₃ : 0 ≤ x := by linarith only [hx]
  have hu : 1 ≤ jetScale B x^(-(u:ℝ)) := by rw [jetScale_power]; exact Real.one_le_exp (by positivity)
  calc
    _ ≤ (P.H^B+2*M)*jetScale B x^(-(u:ℝ)) := by
      rw [add_mul,← mul_assoc 2]
      exact add_le_add (hT.trans (le_mul_of_one_le_right (P.pow_pos _).le hu)) le_rfl
    _ ≤ P.H^(4*B)*jetScale B x^(-(u:ℝ)) :=
      mul_le_mul_of_nonneg_right (h₂.trans (P.pow_mono (by omega))) (zero_le_one.trans hu)
    _ = _ := by
      change exp x ^ (4*B) * _ = _
      rw [jetScale_power,jetScale_power,← Real.exp_natCast_mul,← Real.exp_add]
      push_cast
      exact congrArg _ (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
