module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Comparison.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Sum
import Mathlib.Tactic.Positivity

/-! Uniform comparison of two bounded magnetic rows. The common
radius is chosen before the rows. Their coefficient ratio cancels the
projection of the matched difference at this radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay

open Critical MeasureTheory StatisticalMechanics Filter
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {Δ α c r lo hi : ℝ} {U : Row}

theorem comparison (hp : Positive μ Δ) (hc : ConformalLaw μ Δ) (hΔ : Δ ≤ 1)
    (hα : 0 < α) (hc₀ : 0 < c) (hr : 0 < r) (hu : U.localCell) (hs : U.square μ)
    (hlo : 0 < lo) (_hhi : lo ≤ hi) :
    ∃ M : ℝ, 0 < M ∧ ∀ W ξ : ℝ, 0 < ξ → ∀ᶠ m : ℕ in atTop,
      ∀ X Y : Row, X.localCell → Y.localCell → X.bounded → Y.bounded →
        CellPowers μ Δ α c r X U → CellPowers μ Δ α c r Y U →
        (∀ a : ℝ, CellPowers μ Δ α c r (remainder X Y a) U) →
        (∀ s : Spacing, s.val ≤ r →
          Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ) ∈ Set.Icc lo hi) →
        (∀ s : Spacing, s.val ≤ r →
          Sphere.coefficient μ Δ s (Y.anchor Δ) (U.anchor Δ) ∈ Set.Icc lo hi) →
        ∃ ρ ∈ Set.Icc (lo/hi) (hi/lo),
          (ρ-1)^2 ≤ M * Row.pair μ (remainder X Y 1) (remainder X Y 1) ∧
          ∀ w : Site → ℝ, (∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) →
          (∫ ω, (∑ i ∈ box m, w i * (((width m:ℝ)^Δ) *
            ((remainder X Y ρ).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤
            ξ * Row.pair μ (remainder X Y 1) (remainder X Y 1) := by
  let M := (c * lo^2)⁻¹
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,fun W ξ hξ => ?_⟩
  have hD : 0 < 2*(1+M) := by positivity
  filter_upwards [small hp hc hΔ hα hc₀ hr hu W (div_pos hξ hD)] with m hm
  obtain ⟨s,hd,ht⟩ := hm
  intro X Y hx hy hX hY _ _ h hA hB
  obtain ⟨ρ,hρ,hz,he⟩ := estimate hp hc hx hy hu (hX.square μ) (hY.square μ) hs
    (h 1) hd hlo (hA s hd) (hB s hd)
  refine ⟨ρ,hρ,he,fun w hw => ?_⟩
  have hr' : (remainder X Y ρ).square μ := (hX.square μ).join (hY.square μ) _ _
  refine (ht _ (hx.join hy 1 (-ρ)) hr' (h ρ) hz w hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound (hX.square μ) hY he)
    (div_pos hξ hD).le).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hD.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay
