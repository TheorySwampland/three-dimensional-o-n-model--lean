module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Logarithm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the logarithmic panel and the shift rate uniformly before inspecting either input law. -/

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
variable {F C₀ : ℝ}

set_option maxHeartbeats 600000 in
theorem JetRadius.forward_eventually (h : JetRadius B t j I (2^(t+1)*(2*k)) u R d (min e W) b (min c c'))
    (hB : 24*(t+2)+61+len ≤ B) (hk : 2 ≤ k)
    (hj : Fibre.order (t+1) (2*k) ≤ j) (hj' : 2*(2*k) ≤ j) (hi : (jetReserve B t+1)*j ≤ I)
    (hd : 0 < d) (he : 0 < e) (hb : 0 < b) (hc : 0 < c) (hc' : 0 < c') (hW : 0 < W)
    (hL : 0 ≤ L) (D C C' T M κ : ℝ) (m a card : ℕ)
    (hF : 0 < F) (hf : (jetLength (2*t+5):ℝ)*(R+1) ≤ F)
    (hσ : 0 < σ) (hσ' : σ*(F*(1+4*B)+1) ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∃ (P : Precision) (s n l : ℕ),
      ForwardPaid P κ (jetScale B x) d D e b c C c' C' W T L σ M u a t m k j I s n l ⌈F*(1-log (jetScale B x))⌉₊ len card := by
  have hB₀ : 1 ≤ B := by omega
  have h₀ : 0 < F*(1+4*B)+1 := by positivity
  filter_upwards [eventually_ge_atTop (256:ℝ),jetBudget_eventually B t,
    forward_window hB₀ a m t κ h₀ hL,eventual_constant D,eventual_constant C,eventual_constant C',
    eventual_constant (len:ℝ),eventual_constant (card:ℝ),eventual_constant (T*(1-exp (-W))⁻¹),
    eventual_constant (flowCost d (2*D)*(1-exp (-d))⁻¹),eventual_constant (2*M),
    eventual_constant (2*(1-exp (-σ))⁻¹),eventual_constant (exp σ*(1-exp (-(σ/2)))⁻¹)]
    with x hx hu hw hD hC hC' hlen hcard hT hU hM hi₁ hi₂
  let N := ⌈F*(1-log (jetScale B x))⌉₊
  obtain ⟨hs,hN⟩ := forward_range (N := N) hB₀ hx h.one hF hf rfl
  obtain ⟨hw',hcap⟩ := hw hx N hN
  have hr : σ*N ≤ x := by
    refine (mul_le_mul_of_nonneg_left hN hσ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by linarith only [hx]) hσ'
  exact ⟨jetPrecision B t hx,N/jetLength (2*t+5),
    h.forward_paid hB hk hj hj' hi hd he hb hc hc' hW hσ hx rfl hs hr hw' (hu hx)
      hcap hD hC hC' hlen hcard hT hU hM hi₁ hi₂⟩

set_option maxHeartbeats 600000 in
theorem JetRadius.forward_uniform (h : JetRadius B t j I (2^(t+1)*(2*k)) u R d (min e W) b (min c c'))
    (hB : 24*(t+2)+61+len ≤ B) (hk : 2 ≤ k)
    (hj : Fibre.order (t+1) (2*k) ≤ j) (hj' : 2*(2*k) ≤ j) (hi : (jetReserve B t+1)*j ≤ I)
    (hd : 0 < d) (he : 0 < e) (hb : 0 < b) (hc : 0 < c) (hc' : 0 < c') (hW : 0 < W)
    (hL : 0 ≤ L) (D C C' T M κ : ℝ) (m a card : ℕ) (h₀ : 0 < C₀) :
    ∃ F ≥ C₀, ∃ σ > (0:ℝ), σ ≤ d ∧ ∃ η > (0:ℝ), ∀ y > (0:ℝ), y ≤ η →
      ∃ (P : Precision) (s n l : ℕ),
        ForwardPaid P κ y d D e b c C c' C' W T L σ M u a t m k j I s n l ⌈F*(1-log y)⌉₊ len card := by
  let F := max C₀ ((jetLength (2*t+5):ℝ)*(R+1))
  have hF : 0 < F := h₀.trans_le (le_max_left _ _)
  let σ := min d (1/(F*(1+4*B)+1))
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ' : σ*(F*(1+4*B)+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨x,hx⟩ := eventually_atTop.mp
    (h.forward_eventually hB hk hj hj' hi hd he hb hc hc' hW hL D C C' T M κ m a card
      hF (le_max_right _ _) hσ hσ')
  refine ⟨F,le_max_left _ _,σ,hσ,min_le_left _ _,jetScale B x,Real.exp_pos _,?_⟩
  intro y hy hxy
  have hB₀ : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  let z := -log y/(4*B)
  have hz : x ≤ z := by
    have hh := Real.log_le_log hy hxy
    rw [jetScale,Real.log_exp] at hh
    exact (le_div_iff₀' (by positivity : (0:ℝ) < 4*B)).mpr (by linarith only [hh])
  have heq : jetScale B z = y := by
    rw [jetScale,show 4*(B:ℝ)*z = -log y from mul_div_cancel₀ _ (by positivity),
      neg_neg,Real.exp_log hy]
  simpa only [heq] using hx z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
