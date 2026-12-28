module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibration takes place exclusively in the full state. The
marker and the sharp cell reading can use different magnetic windows
subject to common lower mass and upper weight bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {α C K V a ε : ℝ} {l d : ℕ}

theorem full_wire (g : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (h : 16*K^2*C ≤ (d:ℝ)/l) (h₁ : FirstRate ν 0 l d K)
    (x : Pattern 2 (box l)) (i : Fin 2) :
    |wire betaChi ν (box d) (box l) x i| ≤ K*(leg ν d / leg ν l) := by
  have hw := h₁.actual ν hd
  rw [origin,origin] at hw
  have hs := first_small g hl hd h
  have ht : harmonic betaChi ν (box d) (box l) 1 ≤ 1/8 := by linarith only [hw,hs]
  rw [← mul_div_assoc]
  exact ((FreeReference.full g.free _).wire_le (Critical.Cut.box_subset hd) ht x i).trans hw

theorem calibrated (g : Growth ν α C) (hK : 0 < K) (ha : 0 < a) (V : ℝ)
    (hε : 0 < ε) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ δ r R : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ R ∧
      ∀ {l d : ℕ} {u v : Site → ℝ} {F : Fin 2 → Ω → ℝ},
      1 ≤ l → l ≤ d → 16*K^2*C ≤ (d:ℝ)/l → FirstRate ν 0 l d K →
      Profile ν l a V u → Profile ν l a V v → VectorTest (box l) F →
      (∀ σ, |F 0 σ| ≤ 1) →
      (∫ σ, |F 0 σ - ε * Real.sin (t * magnetic (box l) v 0 σ)| ∂ν.toMeasure) ≤ δ →
      0 < response betaChi (box d) (magnetic (box l) u) ∧
        ratio betaChi (box d) F (magnetic (box l) u) ∈ Set.Icc r R := by
  let c := a/(64*C)
  let M := C*V^2
  have hC := g.constant_pos
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨t₀,ht₀,ht⟩ := marker_parameters hε hc hK hm
  refine ⟨t₀,ht₀,?_⟩
  intro t hp hs
  obtain ⟨δ,hδ,hd⟩ := ht t hp hs
  let r := (ε*t*c/2)/(K*(1+M))
  refine ⟨δ,r,max r (K/c),hδ,by unfold r; positivity,le_max_left _ _,?_⟩
  intro l d u v F hl hld hsep h₁ hu hv hf hB he
  have hh := Critical.Cut.box_subset hld
  have hμ := (FreeReference.full g.free (box d)).inside _ hh
  have hρ := div_pos (leg_pos g.free d) (leg_pos g.free l)
  have hu₁ := hu.lower g hl hld
  have hu₂ : (∫ σ, magnetic (box l) u 0 σ ^ 2 ∂ν.toMeasure) ≤ (1+M)^2 := by
    exact (hu.second g hl 0).trans (by nlinarith only [hm,sq_nonneg M])
  have ho := ratio_interval hμ.window hh hf (VectorTest.magnetic _ u)
    (VectorTest.magnetic _ v) (fun x => full_wire g hl hld hsep h₁ x 0) hK hρ hε hp hc hc
    (by positivity) (hv.lower g hl hld) hu₁ (hv.second g hl 0) hu₂ hB he hd
  exact ⟨(mul_pos hc hρ).trans_le hu₁,ho.1,ho.2.trans (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
