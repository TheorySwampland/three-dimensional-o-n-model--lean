module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy.Even
import Mathlib.Tactic.Linarith

/-! Center the local energy at the full-space target by comparing
both predictions to one reference. This argument never needs a
reverse density inequality between free and full spin laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {μ π ν : ProbabilityMeasure Ω} {D A : Finset Site}
    {F : Ω → ℝ} {b E M : ℝ}

theorem wall_sub_const (β : ℝ) (D : Finset Site) (hf : Continuous F) (c : ℝ) (σ : Ω) :
    wall β D (fun τ => F τ - c) σ = wall β D F σ - c := by
  rw [wall,wall,integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _),integral_const,probReal_univ,one_smul]

theorem WallBound.center (h : WallBound β μ π A D b E) (g : WallBound β μ ν A D b E)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site)) (he : evenTest F)
    (hm : Size μ π F M) (hn : Size μ ν F M) (c : ℝ) :
    (∫ σ, wall β D (fun τ => F τ - c) σ ^ 2 ∂π.toMeasure) ≤
      36 * E * M + 3 * ((∫ τ, F τ ∂ν.toMeasure) - c)^2 := by
  let a := ∫ τ, F τ ∂μ.toMeasure
  let t := ∫ τ, F τ ∂ν.toMeasure
  let J := 3 * ((t-a)^2 + (t-c)^2)
  have hi : Integrable (fun σ => 3 * (wall β D F σ - a)^2) π.toMeasure :=
    ((((continuous_wall _ _ hf).sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi.add (integrable_const J)) (ae_of_all _ fun σ => ?_)).trans ?_
  · simp only [Pi.add_apply,wall_sub_const β D hf,J]
    let r := wall β D F σ
    change (r-c)^2 ≤ 3*(r-a)^2 + 3*((t-a)^2+(t-c)^2)
    linarith only [sq_nonneg ((r-a)+(t-a)),sq_nonneg ((r-a)-(t-c)),
      sq_nonneg ((t-a)+(t-c))]
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  have h₁ : (∫ σ, (wall β D F σ - a)^2 ∂π.toMeasure) ≤ 6*E*M := h.even hf hs he hm
  have h₂ : (t-a)^2 ≤ 6*E*M := g.mean hf hs he hn
  change _ + J ≤ 36 * E * M + 3 * (t-c)^2
  unfold J
  linarith only [h₁,h₂]

theorem Size.center (h : Size μ π F M) (hf : Continuous F) :
    (∫ σ, (F σ - 1)^2 ∂π.toMeasure) ≤ 2*M + 2 := by
  have hi : Integrable (fun σ => 2 * F σ ^ 2) π.toMeasure :=
    ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi.add (integrable_const 2)) (ae_of_all _ fun σ => ?_)).trans ?_
  · simp only [Pi.add_apply]
    linarith only [sq_nonneg (F σ + 1)]
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith only [h.square hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
