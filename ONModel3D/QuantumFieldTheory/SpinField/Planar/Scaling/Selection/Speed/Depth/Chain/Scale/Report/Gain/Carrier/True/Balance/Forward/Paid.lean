module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Nest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use a common jet precision for both sensor families, the transported shifts and the physical tails. -/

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

structure ForwardPaid (P : Precision) (κ y d D e b c C c' C' W T L σ M : ℝ)
    (u a t m k j I s n l N len card : ℕ) : Prop where
  scene : Scene P κ y d D e b u a t m (2*k) j I s n l N len card
  cap : L*(1+(N:ℝ))^3 ≤ P.H
  observed : C*exp (-(c*s)) ≤ P.E^(2^(t+1)*(2*k))
  stages : C'*exp (-(c'*s)) ≤ P.E^(2^(t+1)*(2*k))
  raw : T*(1-exp (-W))⁻¹*exp (-(W*N)) ≤ P.err 1
  shift : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1
  price : forwardCost P t len s N σ D + 2*(M*y^(-(u:ℝ))) ≤ y^(-((u+1:ℕ):ℝ))
  accuracy : P.err (24*(t+2)+55+len) ≤ y^(((t+1:ℕ):ℝ)/2)

theorem jetPrecision_paid (hx : 256 ≤ x) (hs : R*x ≤ N) (hd : 0 < d)
    (hr : (jetReserve B t:ℝ) ≤ d*R) (hM : M ≤ exp x) :
    M*exp (-(d*N)) ≤ (jetPrecision B t hx).err 1 := by
  rw [Precision.err,pow_one]
  exact mul_le_mul hM (jetPrecision_tail hx hs hd hr) (Real.exp_pos _).le (Real.exp_pos _).le

set_option maxHeartbeats 600000 in
theorem JetRadius.forward_paid (h : JetRadius B t j I (2^(t+1)*(2*k)) u R d (min e W) b (min c c'))
    (hB : 24*(t+2)+61+len ≤ B) (hk : 2 ≤ k)
    (hj : Fibre.order (t+1) (2*k) ≤ j) (hj' : 2*(2*k) ≤ j) (hi : (jetReserve B t+1)*j ≤ I)
    (hd : 0 < d) (he : 0 < e) (hb : 0 < b) (hc : 0 < c) (hc' : 0 < c') (hW : 0 < W)
    (hσ : 0 < σ) (hx : 256 ≤ x) (hs : s = N/jetLength (2*t+5)) (hr : R*x ≤ s)
    (hN : σ*N ≤ x)
    (hw : JetWindow (jetPrecision B t hx) κ (jetScale B x) a t m N)
    (hu : JetBudget (jetPrecision B t hx) (t+1))
    (hL : L*(1+(N:ℝ))^3 ≤ exp x) (hD : D ≤ exp x) (hC : C ≤ exp x) (hC' : C' ≤ exp x)
    (hlen : (len:ℝ) ≤ exp x) (hcard : (card:ℝ) ≤ exp x)
    (hT : T*(1-exp (-W))⁻¹ ≤ exp x) (hU : flowCost d (2*D)*(1-exp (-d))⁻¹ ≤ exp x)
    (hM : 2*M ≤ exp x) (hσ₁ : 2*(1-exp (-σ))⁻¹ ≤ exp x)
    (hσ₂ : exp σ*(1-exp (-(σ/2)))⁻¹ ≤ exp x) :
    ∃ n l : ℕ, ForwardPaid (jetPrecision B t hx) κ (jetScale B x) d D e b c C c' C' W T L σ M u a t m k j I s n l N len card := by
  have hR := zero_le_one.trans h.one
  have hs' : 16 ≤ s := by
    have hz := le_mul_of_one_le_left (by linarith only [hx] : 0 ≤ x) h.one
    exact_mod_cast (by linarith only [hx,hz,hr] : (16:ℝ) ≤ s)
  have hv := hw.size.lower (le_combine N m)
  obtain ⟨n,l,hl,h₁,h₂,h₃,h₄⟩ := forward_layout (by omega : 0 < 2*k) hu hv hs hs'
  have hsN : s ≤ N := by omega
  have hrN := hr.trans (Nat.cast_le.mpr hsN)
  have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hscr : (jetReserve B t:ℝ) ≤ d/j*R := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hj₀).mpr h.screen
  have hd' : (jetReserve B t:ℝ) ≤ d*R :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (show 1 ≤ (j:ℝ) by exact_mod_cast
      (by omega : 1 ≤ j))).trans h.screen
  have he' := h.energy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)
  have hW' := h.energy.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)
  have hc₁ := h.observed.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)
  have hc₂ := h.observed.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)
  refine ⟨n,l,⟨hw,⟨by omega,hi,hd,hD,jetPrecision_decay hx hr hd h.sufficient⟩,
    hu,hj,hj',hl,h₁,h₂,h₃,h₄,hlen,hcard,jetPrecision_tail hx hr (div_pos hd hj₀) hscr,
    (jetScale_small B hx).trans (jetPrecision B t hx).one,
    jetPrecision_tail hx hr he he',jetPrecision_shift hx hr hb h.primitive⟩,
    hL,jetPrecision_separate hx hr hc hC hc₁,jetPrecision_separate hx hr hc' hC' hc₂,
    jetPrecision_paid hx hrN hW hW' hT,jetPrecision_paid hx hrN hd hd' hU,
    jetPrecision_price (t := t) hx (by omega) ?_ hM u,jetPrecision_cost hx (by omega)⟩
  exact (jetPrecision B t hx).forward_cost hσ hD hv hsN (Real.exp_le_exp.mpr hN) hσ₁ hσ₂ hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
