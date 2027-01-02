module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Gain
import Mathlib.Tactic.Positivity

/-! Measure all retained degrees at once. The discarded coefficient is evaluated at the original signed time, regardless of the enlarged domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Filter Asymptotics Meet Network Real
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {j b J C d D M k q : ℕ} {v : ℤ}
    {w : ℕ → ℝ} {l : Filter ℕ} {G L δ σ χ W ρ A : ℝ}




open PowerSeries WordJet
variable {Ω : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ} {O X : Ω → Direction}
    {B R P : ℝ} {n m : ℕ} {Y : Direction}

def Approximation (F : Flow.Frame κ) (S : System Ω κ) (B R : ℝ)
    (O X : Ω → Direction) (Y : Direction) (j n m k : ℕ) (v : ℤ) (E : ℝ) : Prop :=
  ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Y) -
    ((F.period^v)^3)⁻¹ * recent (arm S B O n) (value S B R X n) m q| ≤ E

theorem finite (F : Flow.Frame κ)
    (hv : (v.natAbs:ℝ) ≤ L*W) (hr : R*B^n = F.period^v * F.period^j)
    (hρ : 0 < ρ) (hd : ρ < 1) (hm : m ≤ n) (hJ : j ≤ J)
    (hM : 3*log F.period+1 ≤ M) (hP : M ≤ P)
    (hG : 0 ≤ G) (hW : 0 ≤ W) (hp : 0 < σ) (hσ : σ*J ≤ W)
    (hc : Era.charge κ k ρ ≤ exp W)
    (ha : ∀ q ≤ k, Estimate S B R O X n q ρ (allowance G W*exp (4*σ*J)))
    (he : testNorm k 1 (Y-S.law.law (O*X)) ≤ exp (-(M:ℝ)*j) + exp (-P*J)) :
    Approximation F S B R O X Y j n m k v
      (2*exp (-1*j) + exp (overhead F G L * W) * ρ^m) := by
  have hb := one_le_mul_of_one_le_of_one_le (allowance_one hG hW)
    (Real.one_le_exp_iff.mpr (show 0 ≤ 4*σ*J by positivity))
  intro q hq
  exact (scaled hr (zpow_pos F.period_pos _) hm hρ.le hd hb hq (ha q hq) he).trans
    (add_le_add (absolute F hM hJ hP) (discarded hρ hd hσ hc hq hv m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
