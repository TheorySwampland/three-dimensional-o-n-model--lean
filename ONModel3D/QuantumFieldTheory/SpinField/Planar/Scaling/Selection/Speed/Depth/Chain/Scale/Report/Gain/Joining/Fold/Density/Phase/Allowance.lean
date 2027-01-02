module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Price
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the full inverse-volume factor, one geometric series, and one exterior price at the original logarithmic window. The required precision is independent of the relay length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Meet Network Relay.Era
open Relay.Era.Middle (Priced allowance inverse bound_price)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {j J m k q : ℕ} {v : ℤ}
    {l : Filter ℕ} {w : ℕ → ℝ} {H L ρ E σ χ W δ : ℝ}

def cost (F : Flow.Frame κ) (H L : ℝ) := 3*log F.period*L + 1 + (H+7)

def demand (F : Flow.Frame κ) (H L : ℝ) (M : ℕ) := ⌈cost F H L⌉₊ + (M+1)

theorem covers (F : Flow.Frame κ) (hw : PositiveScale l w) (H L : ℝ) (M : ℕ) :
    ∀ᶠ s in l, w s^(M+1) + exp (cost F H L * window w s) * w s^demand F H L M ≤ w s^M := by
  let a := ⌈cost F H L⌉₊
  have he := hw.growth a (g := fun s => cost F H L * window w s)
    (hw.large.mono fun _ hs => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hs))
  filter_upwards [he,hw.pos,Actual.Residual.absorb_nat hw (Nat.lt_succ_self M) (1+exp a)]
    with s hs hp hh
  rw [demand,pow_add _ ⌈cost F H L⌉₊ (M+1),← mul_assoc]
  rw [add_mul,one_mul] at hh
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le _))).trans hh

variable [Fintype κ]

theorem price (hp : Priced F ρ χ H L W σ E j J k m) (hr : ρ < 1)
    (hv : (v.natAbs:ℝ) ≤ L*W) (hδ : 0 ≤ δ) (hq : q ≤ k) :
    |((F.period^v)^3)⁻¹| * (charge κ q ρ * (allowance H W * exp (4*σ*J)) * δ) ≤
      exp (cost F H L * W) * δ := by
  have hm : charge κ q ρ ≤ exp W := by
    refine le_trans ?_ hp.column
    have := sub_pos.mpr hr
    unfold charge
    gcongr
  have ha := Project.charge_nonneg κ q hr
  have hb : 0 ≤ allowance H W * exp (4*σ*J) := by unfold allowance; positivity
  refine (mul_le_mul (inverse F hv)
    (mul_le_mul_of_nonneg_right (mul_le_mul hm (bound_price hp.dilated) hb
      (Real.exp_pos _).le) hδ) (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
  unfold cost
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
