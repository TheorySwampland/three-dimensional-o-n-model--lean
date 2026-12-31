module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Dual
import Mathlib.Tactic.Positivity

/-! Test the residual of the second prediction against the sign of its first-law conditional mean.
This pays for rare fibres in aggregate without any lower bound on their masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset Carrier.Balance
open UniqueCFT.Report (Law)

variable {X Y I : Type} [Fintype X] [Fintype Y] {p q : Law X} {r s : Law Y}
    {u : X → Y} {ε B : ℝ} {k : ℕ} {f : X → ℝ}

theorem Near.expectation (h : Near p q (ε^k)) (hk : 0 < k) (he : 0 ≤ ε) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) (v : X → I) :
    Moment p k (2*B*ε) (fun x => expect p v f x - expect q v f x) := by
  have hs := sees_expect q v f
  have hb (x : X) : |f x - expect q v f x| ≤ 2*B :=
    (abs_sub ..).trans ((add_le_add (hf x) (expect_bound q v hf x)).trans_eq (two_mul B).symm)
  rw [← expect_offset p v f hs]
  refine Moment.of_scaled hk (by positivity) he (expect_bound p v hb) ?_
  refine dual_mean p v _ fun g hg hg' => ?_
  have hz : q.mean (fun x => (f x - expect q v f x)*g x) = 0 := by
    rw [mean_pull (u := v) (g := g) q hg,expect_offset q v f hs]
    simp
  have hu := h (f := fun x => (f x - expect q v f x)*g x) (by positivity : 0 ≤ 2*B)
    fun x => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg' x)).trans (hb x)
  rwa [hz,sub_zero] at hu

theorem Near.posterior (h : Near p q (ε^k)) (hk : 0 < k) (he : 0 ≤ ε) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) (hp : Image p r u) (hq : Image q s u) :
    Moment r k (2*B*ε) (fun y => poster p r u f y - poster q s u f y) := by
  rw [← hp.moment]
  simpa only [hp.expect,hq.expect] using h.expectation hk he hB hf u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
