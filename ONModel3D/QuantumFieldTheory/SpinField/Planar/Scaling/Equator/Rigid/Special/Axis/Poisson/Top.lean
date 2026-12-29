module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.JetCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Top
import Mathlib.Tactic.Linarith

/-! Uniform upper row comparison away from the angular pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Spectral Set Strip


variable {q b C ε δ τ c : ℝ} {σ : Measure ℝ} {g : ℝ → ℝ}

theorem top (hq : 0 < q) (hb : 0 < b) (h : σ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hε : 0 < ε)
    (hclose : ∀ s, |cost q h g 0 s - target q b σ s| ≤ ε/2)
    (hc' : c ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (hτ : 0 < τ) (Y : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ t : ℝ, δ ≤ |ratio t-c| →
      let d := tip Y a c
      let z := -Real.exp t
      a*z+d ≠ 0 ∧ |Tip.skew a d z| < τ ∧
      cost q h g (Tip.skew a d z) (Tip.zoom a d z) - cost q h g 0 0 ≤
        target q b σ (Strip.top c (ratio t)) - target q b σ 0 + 2*ε := by
  obtain ⟨u,hu,hh⟩ := cost_close hq hg hc h (half_pos hε)
  obtain ⟨v,hv,hv'⟩ := Metric.uniformContinuous_iff.mp
    (target_regular hq hb h).2 (ε/2) (half_pos hε)
  have hp := lt_min hτ (lt_min hu hv)
  filter_upwards [Tip.top (Y := Y) hc' hδ hp] with a ha
  intro t ht
  dsimp only
  obtain ⟨hn,hd,hm⟩ := ha t ht
  have hl := lt_min_iff.mp hd
  refine ⟨hn,hl.1,?_⟩
  let s := Tip.zoom a (tip Y a c) (-Real.exp t)
  have hf := hh _ (lt_min_iff.mp hl.2).1 s
  have hx := hv' (show dist s (Strip.top c (ratio t)) < v by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hm ((min_le_right ..).trans (min_le_right ..)))
  rw [Real.dist_eq] at hx
  linarith only [(abs_le.mp hf).2,(abs_le.mp (hclose s)).2,
    (abs_le.mp (hclose 0)).1,(abs_lt.mp hx).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
