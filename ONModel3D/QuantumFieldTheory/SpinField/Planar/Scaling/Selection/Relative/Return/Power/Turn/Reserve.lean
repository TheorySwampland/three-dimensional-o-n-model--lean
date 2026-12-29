module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Corridor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform relative replacement at the actual moving-shell
threshold and on the original finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Filter Finset StatisticalMechanics MeasureTheory NonGaussian UniqueCFT.Entropy
open Equator.Window Equator.Window.Ramp
open Budget.Plan Budget.Plan.Grid Budget.Plan.Scale
open Budget.Trial
open Budget.Trial.Relay (FreeExterior)
open LayerBridge.Surface (InRegion)
open scoped Real

variable {ν : State} {α C E C' γ κ U : ℝ} {J : ℕ}

def ShellReplacement (a : Reserve α J) (ν : State) (C U κ : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {J₀ P S Λ V : Finset Site}
    (t : Grid ν R N) (G : Gap c R S) (σ : SpinConfiguration 2)
    (X Z : ℝ) (Y₀ Y : Panel),
    let μ := volumeLaw betaChi Λ 0 σ
    let W := t.W G J₀
    t.Matches a C i → 1/G.width ≤ N^t.β → N^4 ≤ R →
    InRegion betaChi V μ → V ⊆ Λ → J₀ ∪ W ∪ P ⊆ V → Disjoint P W →
    Disjoint Y₀.support W → Y₀.Fits V Z → Y.Fits W Z →
    0 < X → X ≤ boxSum ν R → 0 ≤ Z → Z/X ≤ U * (precision t.α ν R t.r / boxSum ν R) →
    (∀ e : Set White.Sample,
      (∫ q in e, max (Budget.Centered.increment μ X V J₀ P W Y₀ q) 0 ∂White.law μ X) ≤
        N^10 * √((White.law μ X).real e)) →
      Restoration.Replaced t k (t.U G J₀) μ X V P (truth J₀ ∪ Y₀.read) Y W κ

theorem shell_replacement (h : Growth ν α C) (a : Reserve α J)
    (b : Bridge.Calibration ν E C' γ)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*κ ≤ tolerance α)
    (hU : 0 ≤ U) (k : ℕ) : ShellReplacement a ν C U κ k := by
  have hf : step J ≤ tolerance α := by
    unfold tolerance separation
    linarith only [hs,hh]
  have hε : 0 < tolerance α/4 := by
    unfold tolerance separation margin
    have := h.pos
    positivity
  obtain ⟨F,hF,hprice⟩ := Bridge.Relative.finite b hε (k+2)
  obtain ⟨K,H,hK,hH,h₁,h₂⟩ := Wired.rates_of_growth h
  have htail := eventually_relay_ready (tailOrder k) h.pos hh Current.bounded_twist
    hK hH.le h₁ h₂ (Smoothing.Mirror.estimates h Current.bounded_twist hK hH.le h₁ h₂) C
  have htrial := Budget.Trial.Relay.eventually_trial h.pos hh C (4*C*K)
  obtain ⟨D,hD,hd⟩ := Row.square h
  have hsta := eventually_stability_threshold h.pos hh (Row.cost E C D)
    (k := tailOrder k) (by unfold tailOrder; omega)
  let B := max 1 (500*(2*U)*F*C)
  have hB : 1 ≤ B := le_max_left _ _
  have hF' : 500*(2*U)*F*C ≤ B := le_max_right _ _
  filter_upwards [eventually_prepared h.pos h.small hh hf C (2*U) B (by positivity),
    htail, htrial, hsta] with N hprep hrelay hbase hmoment
  intro R i c J₀ P S Λ V t G σ X Z Y₀ Y μ W hm hw hr hμ hΛ hV hp hy' hy₀ hy hx _ hz hu hcost
  have p := hprep t hm.growth hm.constant hm.steps hr
  have hd' : precision t.α ν R t.r / boxSum ν R ≤ whitePrice ν t.α R t.r := by
    simpa only [one_mul] using t.precision_bound (F := 1) (r := R) (by rw [one_mul])
  have hu' : 2*Z/X ≤ 2*U * whitePrice ν t.α R t.r := by
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hd' hU)) zero_le_two
  refine Restoration.replaced_of_withheld t G σ hF
    (by rw [hm.growth]; exact hprice) p (by rw [hm.steps,hm.growth]; exact hs)
    (by rw [hm.constant]; exact hF') (by rw [hm.growth]; exact hκ)
    hμ hΛ hw hV hp hy₀ hy hy' hx hz hu' ?_
  intro _ q
  have hv : W ⊆ V := subset_union_right.trans (subset_union_left.trans hV)
  obtain ⟨hlim,hlocal⟩ := Budget.Plan.limited hz hy₀ hy hv
  have hproj := project q (tailOrder k) hK
    (by rw [hm.growth,hm.constant,hm.steps]; exact hbase)
    (by rw [hm.growth,hm.constant,hm.steps]; exact hrelay)
    hw hμ (FreeExterior.finite hΛ σ) hV
  have hstab := stability b hD hd p q hμ hw hV hx hlim hu' (by
    rw [hm.growth,hm.constant,hm.steps]
    exact hmoment)
  refine withheld q k hμ hw hV hp hy.1 hlocal hproj hstab hB ?_
  rwa [Visit.mask_disjoint hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
