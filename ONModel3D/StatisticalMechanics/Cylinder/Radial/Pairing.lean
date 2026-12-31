module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Completion
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral
import Mathlib.Tactic

/-! The real-field drift pairs with a sign-invariant observable. Rotate
one spin at a time before averaging its hidden sign. The visible
polynomial test and the conditional gradient survive this averaging. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory MvPolynomial
open FixedCenter.Large.Projection (Poly ev visible outside mem_outside continuous_ev rot
  changes_ev ev_add ev_mul ev_neg ev_sum visible_pderiv)
open FixedCenter.Large.Sign (Blind blind_ev)
open LayerBridge.Capacity (Changes variation)
open Ghost (law full drift)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}
    {F : (T → Spin N) → ℝ}

private theorem projection (β : ℝ) (p : Site →+ T) (h : ℝ)
    (hF : Continuous F) (hb : Blind 0 F) {ψ : Poly T N} (hψ : ψ ∈ visible T 0 0) :
    (∫ σ, F σ * Ghost.flux β p h ψ σ ∂law N β p h) =
      ∫ σ, ev (drift 0 (full N β p h) ψ) σ * F σ ∂law N β p h := by
  have he (σ : T → Spin N) :
      Sign.expectation (Sign.action β p h) (ev (drift 0 (full N β p h) ψ)) σ =
        Ghost.flux β p h ψ σ := by
    rw [← Ghost.fluxC_full β p h hψ,Sign.expectation,div_eq_inv_mul]
    simp only [← Ghost.ev_full]
    rfl
  rw [Sign.integral_expectation β p h (continuous_ev _) hF hb]
  exact integral_congr_ae (ae_of_all _ fun σ =>
    (mul_comm _ _).trans (congrArg (· * F σ) (he σ).symm))

private theorem single (hF : Continuous F) (hc : c ≠ 0) (i : T) {f : (T → Spin N) → ℝ}
    (hf : Continuous f) (hb : Blind 0 f)
    (ht : Changes 0 c (Pi.single i 1) F (fun σ => Sign.axis σ i * f σ))
    {q : Poly T N} (hq : q ∈ visible T 0 0) :
    (∫ σ, ev (rot 0 c (Pi.single i 1) q + q * rot 0 c (Pi.single i 1) (full N β p h)) σ *
      F σ ∂law N β p h) =
    -(∫ σ, Sign.field β p h σ i * f σ * ev q σ ∂law N β p h) := by
  let μ := law N β p h
  let R := rot 0 c (Pi.single i 1)
  let A (σ : T → Spin N) := Sign.axis σ i * f σ
  have ha : Continuous A :=
    ((continuous_apply i).comp Sign.continuous_axis).mul hf
  have hq' := continuous_ev q
  have hr := continuous_ev (R q)
  have hd : Changes 0 c (Pi.single i 1) (fun σ => F σ * ev q σ)
      (fun σ => A σ * ev q σ + F σ * ev (R q) σ) :=
    fun t σ => (ht t σ).fun_mul (changes_ev hc.symm (Pi.single i 1) q t σ)
  have hrot := changes_ev hc.symm (Pi.single i 1) (full N β p h)
  rw [show ev (full N β p h) = Sign.action β p h from funext (Ghost.ev_full β p h)] at hrot
  have hi := variation Sign.continuous_action (continuous_ev (R (full N β p h)))
    (hF.mul hq') ((ha.mul hq').add (hF.mul hr)) hrot hd
  rw [← Sign.integral_action_eq,← Sign.integral_action_eq] at hi
  have hj {V : (T → Spin N) → ℝ} (hv : Continuous V) : Integrable V μ :=
    hv.integrable_of_hasCompactSupport (.of_compactSpace _)
  erw [integral_add (hj (ha.mul hq')) (hj (hF.mul hr))] at hi
  have hfb : Blind 0 (fun σ => f σ * ev q σ) :=
    fun ε σ => congrArg₂ (· * ·) (hb ε σ) (blind_ev hq ε σ)
  have hai : Continuous (fun σ : T → Spin N => Sign.axis σ i) :=
    (continuous_apply i).comp Sign.continuous_axis
  have hload := Sign.integral_expectation β p h hai (hf.mul hq') hfb
  simp only [Pi.mul_apply,← mul_assoc,Sign.expectation_axis] at hload
  erw [← hload]
  have he (σ : T → Spin N) :
      ev (R q + q * R (full N β p h)) σ * F σ =
      F σ * ev (R q) σ + F σ * ev q σ * ev (R (full N β p h)) σ := by
    rw [ev_add,ev_mul]
    ring
  change (∫ σ, ev (R q + q * R (full N β p h)) σ * F σ ∂μ) =
    -(∫ σ, A σ * ev q σ ∂μ)
  simp_rw [he]
  erw [integral_add (hj (hF.mul hr)) (hj ((hF.mul hq').mul (continuous_ev _)))]
  simp only [Pi.mul_apply] at hi ⊢
  linarith only [hi]

theorem pairing (hF : Continuous F) (hb : Blind 0 F) (f : Fin N → (T → Spin N) → T → ℝ)
    (hf : ∀ c, c ≠ 0 → ∀ i, Continuous (fun σ => f c σ i) ∧
      Blind (0 : Fin N) (fun σ => f c σ i) ∧
      Changes 0 c (Pi.single i 1) F (fun σ => Sign.axis σ i * f c σ i))
    (ψ : Poly T N) (hψ : ψ ∈ visible T 0 0) :
    (∫ σ, F σ * Ghost.flux β p h ψ σ ∂law N β p h) =
      ∑ c ∈ outside (0:Fin N) 0, ∫ σ, ∑ i, Sign.field β p h σ i * f c σ i *
        Ghost.w ψ c σ i ∂law N β p h := by
  let P (c : Fin N) (i : T) :=
    rot 0 c (Pi.single i 1) (pderiv (i,c) ψ) +
      pderiv (i,c) ψ * rot 0 c (Pi.single i 1) (full N β p h)
  let μ := law N β p h
  have he (σ : T → Spin N) : ev (drift 0 (full N β p h) ψ) σ * F σ =
      -∑ c ∈ outside (0:Fin N) 0, ∑ i, ev (P c i) σ * F σ := by
    simp only [drift,ev_neg,ev_sum,neg_mul,Finset.sum_mul,P]
    rw [Finset.sum_comm]
  have hi (c : Fin N) (i : T) : Integrable (fun σ => ev (P c i) σ * F σ) μ :=
    ((continuous_ev _).mul hF).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [projection β p h hF hb hψ]
  simp_rw [he]
  rw [integral_neg,integral_finsetSum _ fun c _ => integrable_finsetSum _ fun i _ => hi c i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := (mem_outside.mp hc).1
  have hl (i : T) : Continuous (fun σ => Sign.field β p h σ i * f c σ i) :=
    (Sign.continuous_field i).mul (hf c hc' i).1
  erw [integral_finsetSum _ fun i _ => hi c i,← Finset.sum_neg_distrib,
    integral_finsetSum _ fun i _ =>
      ((hl i).mul (continuous_ev (pderiv (i,c) ψ))).integrable_of_hasCompactSupport
        (.of_compactSpace _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h₁,h₂,h₃⟩ := hf c hc' i
  exact neg_eq_iff_eq_neg.mpr (single hF hc' i h₁ h₂ h₃ (visible_pderiv hψ (i,c)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
