module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Comparison

/-! Uniform comparison for any two restart depths in the calibrated
family. Both response intervals are obtained from the wall estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology BoundedContinuousFunction
local notation "Ω" => SpinConfiguration 2
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Stress (ConformalLaw)

open Stress.Fixed.Construction.Mesh.Root (embed)

def Relative (μ : FieldLaw 2) (m : ℕ) (Δ W ξ M a₀ : ℝ) (X Y : Row) : Prop :=
  ∃ ρ : ℝ, a₀ ≤ ρ ∧
    (ρ-1)^2 ≤ M * Row.pair μ (remainder X Y 1) (remainder X Y 1) ∧
    ∀ w : Site → ℝ, (∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) →
    (∫ ω, (∑ i ∈ box m, w i * (((width m:ℝ)^Δ) *
      ((remainder X Y ρ).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤
      ξ * Row.pair μ (remainder X Y 1) (remainder X Y 1)

variable {μ : FieldLaw 2} {U : Row} {Δ α c r lo hi B : ℝ}

theorem relative (hp : Positive μ Δ) (hc : ConformalLaw μ Δ) (hΔ : Δ ≤ 1)
    (hα : 0 < α) (hc₀ : 0 < c) (hr : 0 < r) (hr' : r ≤ 1)
    (hu : U.localCell) (hv : U.square μ) (hn : Row.pair μ U U = 1)
    (href : ∀ s : Spacing, s.val ≤ 1 →
      c * s.val^(2*Δ) ≤ form μ Δ s (U.anchor Δ) (U.anchor Δ))
    (hlo : 0 < lo) (hhi : lo ≤ hi) (A : ℝ) (hB : 0 ≤ B) :
    ∃ M a₀ : ℝ, 0 < M ∧ 0 < a₀ ∧ ∀ W ξ : ℝ, 0 < ξ → ∀ᶠ m : ℕ in atTop,
      ∀ X Y : Row, X.localCell → Y.localCell → X.bounded → Y.bounded →
      Radial μ Δ α r lo hi A B X U → Radial μ Δ α r lo hi A B Y U →
      Relative μ m Δ W ξ M a₀ X Y := by
  obtain ⟨R,hR,hR',hs⟩ := choose_radius hr hα hc₀ hlo hB
  have hlo' := half_pos hlo
  have hhi' : lo/2 ≤ hi+lo/2 := le_add_of_nonneg_left (hlo.le.trans hhi)
  obtain ⟨M,hM,h⟩ := Decay.comparison hp hc hΔ hα hc₀ hR hu hv hlo' hhi'
  refine ⟨M,(lo/2)/(hi+lo/2),hM,div_pos hlo' (hlo'.trans_le hhi'),fun W ξ hξ => ?_⟩
  filter_upwards [h W ξ hξ] with m hm
  intro X Y hx hy hX hY fx fy
  have h₀ := hR'.trans hr'
  have hf (s : Spacing) (ht : s.val ≤ R) := href s (ht.trans h₀)
  have h₁ := hX.square μ
  have h₂ := hY.square μ
  have p₁ := (fx.shrink hR').powers hc hB hx hu h₁ hv hc₀ h₀ hf
  have p₂ := (fy.shrink hR').powers hc hB hy hu h₂ hv hc₀ h₀ hf
  have p₃ (a : ℝ) := ((fx.sub fy hc hlo h₁ h₂ hv a).shrink hR').powers hc
    (by positivity) (hx.join hy _ _) hu (h₁.join h₂ _ _) hv hc₀ h₀ hf
  obtain ⟨ρ,hρ,he,hw⟩ := hm X Y hx hy hX hY p₁ p₂ p₃
    (fun s ht => fx.interval hc hu h₁ hv hx hn hc₀ hlo (ht.trans hR') (hf s ht) (hs s ht))
    (fun s ht => fy.interval hc hu h₂ hv hy hn hc₀ hlo (ht.trans hR') (hf s ht) (hs s ht))
  exact ⟨ρ,hρ.1,he,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
