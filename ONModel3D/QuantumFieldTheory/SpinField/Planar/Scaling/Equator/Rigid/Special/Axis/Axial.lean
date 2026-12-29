module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Principle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Energy

/-! Axial maximum principle for a physical family with the time-axis
Gram matrix and the upper form inequality on real even tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open MeasureTheory Filter Complex Set Spectral Strip
open Poisson (transform target)
open Tip (shift bend logRate)
open scoped ContDiff Topology ComplexConjugate InnerProductSpace Real

variable {σ : Measure ℝ} {q b C ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Y : ℝ → (ℝ → ℝ) → E} {A : ℝ → ℝ → ClosedSubmodule ℝ E}

theorem axial_maximum (hq : 0 < q) (hb : 0 < b)
    (h : σ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hm : ∀ s, target q b σ s ≤ target q b σ 0)
    (hY : ∀ a, ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ⟪Y a f,Y a g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂σ)
    (hA : ∀ a d : ℝ, 0 < a → 0 < d → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ Ioo (-a) d → Y a f ∈ A a d)
    (hu : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, g (-x) = g x) →
      ∀ᶠ L : ℝ in atTop,
        UpperTest (deviation (Strip.reading A (fun a => Y a g))
          (∫ x, x * ‖transform g x‖ ^ 2 ∂σ) 1 L) ∧
        ∀ᶠ a : ℝ in atTop, ∀ d, L < d → Endpoint (A a d) (Y a g)) :
    ∀ v, target q b σ v = target q b σ 0 := by
  refine principle (E := E) (Poisson.target_regular hq hb h).1 hm ?_
  intro ε hε
  obtain ⟨g,he,hg,hc,hclose,P,hP,hcal⟩ := calibration hq hb h hm hε
  obtain ⟨R,hR,τ,hτ,K,hK,htrial⟩ := lift_trial hq hg hc he h hε hY hA
  obtain ⟨L,hL,ht,hl⟩ := ((eventually_gt_atTop (max R P)).and (hu g hg hc he)).exists
  obtain ⟨hLR,hLP⟩ := max_lt_iff.mp hL
  have hp := hR.trans hLR
  rw [← energy_eq hq hg hc h] at ht
  have hw : ∀ᶠ a : ℝ in atTop, ∀ d : ℝ, L < d →
      ∃ (X : ℂ → E) (V : E) (r : ℝ), X 0 = Y a g ∧ Endpoint (A a d) (X 0) ∧
        Half.Bounded X ∧ (∀ t : ℝ, X t ∈ A a d) ∧ HasDerivAt (fun t : ℝ => X t) V 0 ∧
        Tip.join a d * energy q h g - ε ≤ (⟪X 0,V⟫_ℂ).im ∧ |r| ≤ ε ∧
        (∀ t : ℝ, ‖X t‖^2 ≤ ‖X 0‖^2 + r*base t + ε*base t^2) ∧
        (∀ t : ℝ, ‖X (t+π*I)‖^2 ≤ K) ∧ ‖X 0‖ ^ 2 = cost q h g 0 0 ∧
        ∀ t : ℝ,
          let u := -Real.exp t
          a*u+d ≠ 0 → |Tip.skew a d u| < τ →
          ‖X (t+π*I)‖ ^ 2 ≤ cost q h g (Tip.skew a d u) (Tip.zoom a d u) := by
    filter_upwards [hl,eventually_gt_atTop L] with a he' ha d hd
    obtain ⟨X,V,hx,hB,hm',hv,hE,hf,hup,ht'⟩ :=
      htrial a d (hLR.trans ha) (hLR.trans hd)
    obtain ⟨r,hr,hh⟩ := hcal a d (hLP.trans ha) (hLP.trans hd)
    have h₀ : ‖X 0‖ ^ 2 = cost q h g 0 0 := by
      simpa only [ofReal_zero,Tip.bend_zero (hp.trans ha) (hp.trans hd),
        Tip.logRate_zero (hp.trans ha) (hp.trans hd)] using hf 0
    refine ⟨X,V,r,hx,by rw [hx]; exact he' _ hd,hB,hm',hv,hE,hr,fun t => ?_,hup,h₀,ht'⟩
    rw [hf,h₀]
    exact hh t
  refine ⟨A,fun a => Y a g,energy q h g,L,ht,floor hp hε hK ?_,?_⟩
  · filter_upwards [hw] with a ha d hd
    obtain ⟨X,V,r,hx,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := ha d hd
    exact ⟨X,V,r,hx,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  intro c hc'
  refine ⟨K,fun δ hδ => ?_⟩
  filter_upwards [hw,eventually_gt_atTop (0:ℝ),
    Poisson.top hq hb h hg hc hε hclose hc' hδ hτ L] with a ha hp' hh
  obtain ⟨X,V,r,hx,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₀,h₉⟩ :=
    ha _ (tip_far hp hp' hc')
  rw [tip_eq] at h₅
  refine ⟨X,V,r,hx,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,fun t ht' => ?_⟩
  obtain ⟨hn,hd,hs⟩ := hh t ht'
  rw [h₀]
  exact (sub_le_sub (h₉ t hn hd) le_rfl).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
