module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A prescribed logarithmic slope fits the polynomial jet window and allows exponential pricing at a smaller positive rate. -/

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

theorem jetScale_logarithmic (hB : 1 ≤ B) (_hL : 0 < L) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ x : ℝ in atTop, L*x ≤ jetScale B x^(-τ) := by
  let v := 4*(B:ℝ)*τ
  have hv : 0 < v := by unfold v; positivity
  filter_upwards [eventually_ge_atTop (2*L/v^2),eventually_ge_atTop (0:ℝ)] with x hx hx'
  rw [jetScale_power]
  have h := (div_le_iff₀ (by positivity : 0 < v^2)).mp hx
  have he := Real.pow_div_factorial_le_exp (v*x) (by positivity) 2
  norm_num [Nat.factorial] at he
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h hx']) he

theorem forward_window (hB : 1 ≤ B) (a m t : ℕ) (κ : ℝ) (hL : 0 < L) (hM : 0 ≤ M) :
    ∀ᶠ x : ℝ in atTop, ∀ hx : 256 ≤ x, ∀ N : ℕ, (N:ℝ) ≤ L*x →
      JetWindow (jetPrecision B t hx) κ (jetScale B x) a t m N ∧
      M*(1+(N:ℝ))^3 ≤ exp x := by
  let τ := (1/2)/(4*(B:ℝ)*(3+(a:ℝ)))
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : 4*(B:ℝ)*τ*(3+(a:ℝ)) ≤ 1/2 := by
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 4*(B:ℝ)*(3+(a:ℝ)))).mp le_rfl
  have h₃ : 4*(B:ℝ)*τ*((3:ℕ):ℝ) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _) :
      ((3:ℕ):ℝ) ≤ 3+(a:ℝ)) (by positivity : 0 ≤ 4*(B:ℝ)*τ)).trans ht
  filter_upwards [jetScale_logarithmic hB hL hτ,jetWindow_eventually a m t κ hB hτ ht,
    jetGrowth m hτ h₃ hM] with x hy hw hc
  exact fun hx N hn => ⟨hw hx N (hn.trans hy),hc N (hn.trans hy) N (le_combine N m)⟩

theorem forward_range (hB : 1 ≤ B) (hx : 256 ≤ x) (hR : 1 ≤ R) (hC : 0 < C)
    (hc : (jetLength (2*t+5):ℝ)*(R+1) ≤ C)
    (hN : N = ⌈C*(1-log (jetScale B x))⌉₊) :
    R*x ≤ ((N/jetLength (2*t+5):ℕ):ℝ) ∧ (N:ℝ) ≤ (C*(1+4*B)+1)*x := by
  have h₀ : 0 ≤ 1-log (jetScale B x) :=
    sub_nonneg.mpr ((Real.log_nonpos (Real.exp_pos _).le (jetScale_small B hx)).trans zero_le_one)
  subst N
  refine ⟨jetLength_lower hB hx hR ((mul_le_mul_of_nonneg_right hc h₀).trans (Nat.le_ceil _)),?_⟩
  apply le_trans (Nat.ceil_lt_add_one (mul_nonneg hC.le h₀)).le
  rw [jetScale,Real.log_exp]
  linarith only [hx,mul_le_mul_of_nonneg_left (by linarith only [hx] : 1 ≤ x) hC.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
