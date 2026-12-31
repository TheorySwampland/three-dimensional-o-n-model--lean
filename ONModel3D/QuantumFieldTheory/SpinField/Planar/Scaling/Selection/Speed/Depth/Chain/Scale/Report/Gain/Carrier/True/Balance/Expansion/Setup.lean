module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common input radius and moment suffice throughout the full
polynomial range of allowed prediction panels. -/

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

variable {B t j : ℕ}

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {e b : ℝ} {u : ℕ}

structure JetSetup (P : Precision) (κ y d D e b c C : ℝ)
    (u a t m k j I s N : ℕ) : Prop where
  window : JetWindow P κ y a t m N
  enough : Sufficient P j I s d D
  budget : JetBudget P (t+1)
  large : 16 ≤ s
  fits : 64*Ring.radius s (t+1) ≤ N
  order : (P.reserve+1)*j ≤ I
  small : y ≤ P.H
  energy : exp (-(e*s)) ≤ P.E
  primitive : y^(-(u:ℝ))*exp (-(b*s)) ≤ P.E
  separate : C*exp (-(c*s)) ≤ P.E^k
  accuracy : P.err (Fibre.exponent (t+1)+26) ≤ y^(((t+1:ℕ):ℝ)/2)

theorem JetRadius.eventually_setup (h : JetRadius B t j I k u R d e b c)
    (hB : Fibre.exponent (t+1)+26 ≤ B)
    (hj : 2 ≤ j) (hi : (jetReserve B t+1)*j ≤ I) (hd : 0 < d) (he : 0 < e)
    (hb : 0 < b) (hc : 0 < c) (D C κ : ℝ) (m a : ℕ) {τ : ℝ}
    (hτ : 0 < τ) (ht : 4*(B:ℝ)*τ*(3+(a:ℝ)) ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ,
      (jetLength t:ℝ)*(R+1)*(1-log (jetScale B x)) ≤ N → (N:ℝ) ≤ jetScale B x^(-τ) →
      ∃ P : Precision, JetSetup P κ (jetScale B x) d D e b c C u a t m k j I (N/jetLength t) N := by
  have hB₀ : 1 ≤ B := by omega
  filter_upwards [eventually_ge_atTop (256:ℝ),jetBudget_eventually B t,
    jetWindow_eventually a m t κ hB₀ hτ ht,eventual_constant D,eventual_constant C]
    with x hx hu hw hD hC
  intro N h₁ h₂
  have hs := jetLength_lower hB₀ hx h.one h₁
  have hs' : 16 ≤ N/jetLength t := by
    have hz := le_mul_of_one_le_left (by linarith only [hx] : 0 ≤ x) h.one
    exact_mod_cast (by linarith only [hx,hz,hs] : (16:ℝ) ≤ (N/jetLength t:ℕ))
  exact ⟨jetPrecision B t hx,hw hx N h₂,⟨hj,hi,hd,hD,jetPrecision_decay hx hs hd h.sufficient⟩,
    hu hx,hs',jetLength_fits t N,hi,(jetScale_small B hx).trans (jetPrecision B t hx).one,
    jetPrecision_tail hx hs he h.energy,jetPrecision_shift hx hs hb h.primitive,
    jetPrecision_separate hx hs hc hC h.observed,jetPrecision_cost hx hB⟩

theorem JetRadius.setup (h : JetRadius B t j I k u R d e b c)
    (hB : Fibre.exponent (t+1)+26 ≤ B)
    (hj : 2 ≤ j) (hi : (jetReserve B t+1)*j ≤ I) (hd : 0 < d) (he : 0 < e)
    (hb : 0 < b) (hc : 0 < c) (D C κ : ℝ) (m a : ℕ) :
    ∃ T > (0:ℝ), ∃ τ > (0:ℝ), ∃ η > (0:ℝ), ∀ y > (0:ℝ), y ≤ η →
      ∀ N : ℕ, T*(1-log y) ≤ N → (N:ℝ) ≤ y^(-τ) →
      ∃ P : Precision, JetSetup P κ y d D e b c C u a t m k j I (N/jetLength t) N := by
  have hB₀ : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hR := zero_lt_one.trans_le h.one
  have hL := jetLength_pos t
  let τ := (1/2)/(4*(B:ℝ)*(3+(a:ℝ)))
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : 4*(B:ℝ)*τ*(3+(a:ℝ)) ≤ 1/2 := by
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 4*(B:ℝ)*(3+(a:ℝ)))).mp le_rfl
  obtain ⟨x,hx⟩ := eventually_atTop.mp
    (h.eventually_setup hB hj hi hd he hb hc D C κ m a hτ ht)
  refine ⟨(jetLength t:ℝ)*(R+1),by positivity,τ,hτ,jetScale B x,Real.exp_pos _,?_⟩
  intro y hy hxy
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
