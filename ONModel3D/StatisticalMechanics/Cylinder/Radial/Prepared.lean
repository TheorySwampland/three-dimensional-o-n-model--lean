module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Variance
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Weighted
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Result
import Mathlib.Tactic

/-! Combining the real-field flux inequality, the fourth-moment bounds and the representative resistance estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open ProbabilityTheory Filter
open FixedCenter.Large.Projection (visible outside)
open Cylinder.Sign (Space period conduct)
open PhaseDiagram (PeriodicConfig)

variable {N L : ℕ+} {β K S H : ℝ} {r : ℕ} [NeZero r]

def priceBound (N : ℕ+) (r : ℕ) (β K S : ℝ) :=
  strength N S (factor r (max K (Cylinder.Blocks.constant β r S)))

theorem priceBound_nonneg (N : ℕ+) (r : ℕ) (β K : ℝ) (hS : 0 ≤ S) :
    0 ≤ priceBound N r β K S := by
  unfold priceBound strength factor
  positivity

theorem prepared (hN : 2 ≤ N.val) (hβ : 0 < β) (hL : Even L.val)
    (hH : 1 ≤ H) (hK : 0 < K) (hS : 0 ≤ S) :
    let p := period r L
    let V := (Fintype.card (Space r L) : ℝ)
    let h := H / V
    let μ := Ghost.law N β p h
    let Ω := PeriodicConfig N (Space r L)
    Resistance μ β h p (Sign.field β p h) (conduct β p h) K →
    ∀ (F : Ω → ℝ) (f : Fin N → Ω → Space r L → ℝ), Continuous F →
    FixedCenter.Large.Sign.Blind 0 F →
    (∀ ψ ∈ visible (Space r L) (0 : Fin N) 0, (∫ σ, F σ * Ghost.flux β p h ψ σ ∂μ) =
      ∑ c ∈ outside (0:Fin N) 0, ∫ σ, ∑ i, Sign.field β p h σ i * f c σ i *
        Ghost.w ψ c σ i ∂μ) →
    (∫ σ, (extensive σ - F σ)^2 ∂μ) ≤ S * V →
    (∀ c, c ≠ 0 → ∃ C D, Cylinder.Blocks.Input β p h c (f c) C D S) →
    spread N β p H ≤ priceBound N r β K S / L.val^2 := by
  intro p V h μ Ω hR F f hc hb hp he hi
  have hV : 0 < V := by unfold V; positivity
  have hh : 1 ≤ h * V := by rwa [show h * V = H by unfold h; field_simp]
  have h0 : 0 < h := div_pos (zero_lt_one.trans_le hH) hV
  have hcost : 0 ≤ factor r (max K (Cylinder.Blocks.constant β r S)) := sq_nonneg _
  refine reduced hS hcost (split_variance hc (continuous_extensive N _) he ?_)
  refine Ghost.variance hN hβ.le h0 (by positivity) hc hb f hp fun c hne w hw => ?_
  obtain ⟨C,D,hcd⟩ := hi c hne
  have hB := Cylinder.Blocks.bound hβ (NeZero.pos r) hL hne hS hcd
  exact weighted hR hK hB hh (continuous_pi Sign.continuous_field)
    (continuous_pi fun i => continuous_pi (Sign.continuous_conduct i))
    (continuous_pi hcd.continuous_f) w hw

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
