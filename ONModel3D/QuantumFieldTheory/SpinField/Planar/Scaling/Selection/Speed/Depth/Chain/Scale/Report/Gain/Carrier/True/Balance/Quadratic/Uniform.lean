module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Paid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Obtain a positive threshold uniform over both letter laws, all
potentials with the specified bounds, and all reading schedules. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (loss)

variable {κ M L : ℝ}

variable {w : ℝ} {l : ℕ}

theorem Radii.eventually_paid (hr : Radii R d c w e I k)
    (hk : 2 ≤ k) (hi : 8193*k ≤ I) (hd : 0 < d) (hc : 0 < c)
    (hw : 0 < w) (he : 0 < e) (hL : 0 ≤ L) (D C T κ : ℝ) (l m a : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ P : Precision, ∃ s N : ℕ,
      Paid P κ (exp (-(4096*x))) d D c C w T L e a m k I s N l := by
  have hR := zero_lt_one.trans_le hr.one
  filter_upwards [eventually_ge_atTop (256:ℝ),eventual_word hR a m κ,
    eventual_growth hR m 3 hL,eventual_constant D,eventual_constant (1+C),
    eventual_constant (l:ℝ),eventual_constant (T*(1-exp (-w))⁻¹),
    eventual_constant (flowCost d (2*D)*(1-exp (-d))⁻¹),
    eventual_constant (2*(1-exp (-e))⁻¹),eventual_constant T,
    eventual_constant (flowCost e 1),eventual_constant (exp e*(1-exp (-(e/2)))⁻¹)]
    with x hx hu hcap hD hC hl ht₁ ht₂ hi₀ hT h₁ h₂
  let P := exponential hx
  let s := logRadius R x
  let N := 128*s
  have h₀ : 0 ≤ x := by linarith only [hx]
  have hready := hr.ready hk hi hd hc hx hD hC hl (hu hx)
  have hs : s ≤ N := by unfold N; omega
  have hN : R*x ≤ (N:ℝ) := (logRadius_lower R x).trans (Nat.cast_le.mpr hs)
  have hb := exponential_width hx (logRadius_upper hR h₀) he hr.growth
  have hpay := P.shift_budget hT h₁ h₂
  exact ⟨P,s,N,hready,Real.exp_le_one_iff.mpr (by linarith only [hx]),
    hcap N (le_combine N m),Paid.price hx hN hw hr.raw ht₁,
    Paid.price hx hN hd hr.first ht₂,
    P.primitive he hD ((hu hx).size.lower (le_combine N m)) hs hb hi₀,
    hpay.1.trans (exponential_cost hx),hpay.2.trans (exponential_cost hx),exponential_error hx⟩

theorem Radii.uniform (hr : Radii R d c w e I k)
    (hk : 2 ≤ k) (hi : 8193*k ≤ I) (hd : 0 < d) (hc : 0 < c)
    (hw : 0 < w) (he : 0 < e) (hL : 0 ≤ L) (D C T κ : ℝ) (l m a : ℕ) :
    ∃ η > (0:ℝ), ∀ y > (0:ℝ), y ≤ η → ∃ P : Precision, ∃ s N : ℕ,
      Paid P κ y d D c C w T L e a m k I s N l := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hr.eventually_paid hk hi hd hc hw he hL D C T κ l m a)
  refine ⟨exp (-(4096*u)),Real.exp_pos _,fun y hy hy' => ?_⟩
  have hl := Real.log_le_log hy hy'
  rw [Real.log_exp] at hl
  have hm := hu (-(log y)/4096) (by linarith only [hl])
  rwa [show -(4096*(-log y/4096)) = log y by ring,Real.exp_log hy] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
