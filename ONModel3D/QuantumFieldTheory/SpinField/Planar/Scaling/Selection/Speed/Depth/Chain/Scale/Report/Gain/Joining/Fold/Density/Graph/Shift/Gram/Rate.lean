module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Pay for the finite-dimensional inverse at any prescribed positive exponential rate. The input rate may depend on the Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_radius inverse_difference)
open Real (exp)
open scoped Matrix Classical Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ : Type} [Fintype κ] {k : ℕ} {A M : Matrix κ κ Direction}
    {K d : ℝ}
local notation "d₀" => (Fintype.card κ : ℝ)

open Meet
open Reconcile.Projection (dualPrice)
variable {l : Filter ℕ} {w : ℕ → ℝ} {ε η m : ℝ}

theorem spend (hw : PositiveScale l w) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ s in l, C ≤ exp (ε * window w s) := by
  filter_upwards [hw.window_top.eventually_ge_atTop (C/ε)] with s hs
  exact le_trans (by linarith only [(div_le_iff₀ hε).mp hs]) (Real.add_one_le_exp _)

theorem inverse_price (κ : Type) [Fintype κ] (hw : PositiveScale l w) (hK : 0 ≤ K)
    (k : ℕ) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ᶠ s in l, dualPrice κ k K (exp (η * window w s)) ≤ exp (ε * window w s) := by
  let d := (Fintype.card κ:ℝ)
  let η := ε / ((k:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  filter_upwards [hw.large,spend hw hη ((1+d^2)*((1+2*d^2*K)^k*(2*K)))]
    with s hs hc
  have he := Real.one_le_exp (mul_nonneg hη.le (zero_le_one.trans hs))
  have ha : 1 + 2*d^2*K*exp (η*window w s) ≤ (1+2*d^2*K)*exp (η*window w s) := by
    rw [add_mul,one_mul]
    exact add_le_add_left he _
  calc
    _ ≤ (1+d^2) * (((1+2*d^2*K)*exp (η*window w s))^k * (2*K)) := by
      unfold dualPrice
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity))
        (by positivity)
    _ = (1+d^2)*((1+2*d^2*K)^k*(2*K)) * exp (η*window w s)^k := by rw [mul_pow]; ring
    _ ≤ exp (η*window w s) * exp (η*window w s)^k :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      have h : ((k:ℝ)+1)*η = ε := by
        unfold η
        exact mul_div_cancel₀ _ (by positivity)
      exact congrArg exp (by rw [show η * window w s + (k:ℝ) * (η * window w s) = ((k:ℝ)+1) * η * window w s by ring,h])

theorem budget (κ : Type) [Fintype κ] (hw : PositiveScale l w) (hm : 0 < m) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ᶠ s in l,
      let K := exp (η*window w s)
      let d := exp (-m*window w s)
      (Fintype.card κ:ℝ)^2*K*d ≤ 1/2 ∧ 2*K ≤ exp (ε*window w s) ∧
      (Fintype.card κ:ℝ)*(2*K*(Fintype.card κ*(d*(2*K)))) ≤ exp (-(m/2)*window w s) := by
  let η := min (ε/2) (m/8)
  have hη : 0 < η := by unfold η; positivity
  let d := (Fintype.card κ:ℝ)
  refine ⟨η,hη,?_⟩
  filter_upwards [hw.large,spend hw hη 2,spend hw hη (2*d^2),spend hw hη (4*d^2)]
    with s hs h₂ hd hd'
  have h₀ := zero_le_one.trans hs
  have he := mul_le_mul_of_nonneg_right (show η ≤ ε/2 from min_le_left ..) h₀
  have hr := mul_le_mul_of_nonneg_right (show η ≤ m/8 from min_le_right ..) h₀
  let a := exp (η*window w s)
  let b := exp (-m*window w s)
  refine ⟨?_,?_,?_⟩
  · change d^2*a*b ≤ 1/2
    rw [le_div_iff₀ two_pos,show d^2*a*b*2 = 2*d^2*(a*b) by ring]
    refine (mul_le_mul_of_nonneg_right hd (by unfold a b; positivity)).trans ?_
    unfold a b
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hr,mul_nonneg hm.le h₀]
  · refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [he]
  · change d*(2*a*(d*(b*(2*a)))) ≤ _
    rw [show d*(2*a*(d*(b*(2*a)))) = 4*d^2*(a*(a*b)) by ring]
    refine (mul_le_mul_of_nonneg_right hd' (by unfold a b; positivity)).trans ?_
    unfold a b
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hr,mul_nonneg hm.le h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
