module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Halved

/-! The one-band work estimate before identifying a radial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

variable {M U : ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}
  {B : ℝ} {b : ℕ → ℝ}
  {W W' : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

/-- Compare the two turns by the pressure difference on the left
arc, together with the separate entropy identities for the unequal
shape and the two isolated corners. The coordinate t is logarithmic. -/
theorem Angles.adjacent_of_entropy {Ω : Type*} [MeasurableSpace Ω]
    (h : Angles Q M U B) (hb : Aperture b B)
    (hd : ∀ j : ℕ, 2 * b (j + 1) = b j) (hB : B ≤ Real.pi / 2)
    (hv : Variation (M ∘ b) G W) (hw : Directed W)
    (hi : ∀ a t j, IntervalIntegrable (edge W' a t j) volume (-(a : ℝ)) a)
    (hforce : ∀ j x y, ∃ (μ : Measure Ω) (θ p : Ω → ℝ),
      (∀ᵐ z ∂μ, θ z ∈ Icc 0 (b (j + 1)) ∧ 0 ≤ p z) ∧
      Integrable (fun z => Real.sin (θ z) * p z) μ ∧
      W (j + 1) x y - W' j x y = Real.exp x / b (j + 1) *
        (∫ z, (1 - Real.cos (θ z)) * p z ∂μ) ∧
      U (b (j + 1)) x y - Q x y (b (j + 1)) (b (j + 2)) =
        Real.pi * (Real.exp x + Real.exp y) * (∫ z, Real.sin (θ z) * p z ∂μ))
    (hshape : ∀ a t j, ∃ D E F J : ℝ,
      b (j + 2) * (edge (cross Q b) a t j a - edge (cross Q b) a t j (-(a : ℝ))) =
        b (j + 2) * D / 2 + Real.pi * (F - J) ∧
      Real.pi * E = b (j + 1) * (D / 2 - radial G a t (j + 1)) ∧
      Real.pi * F = b (j + 2) * (D / 2 - radial G a t (j + 2)) ∧
      J = E - b (j + 1) * (∫ s in (-(a : ℝ))..(a : ℝ), edge W' a t j s)) :
    Adjacent (M ∘ b) G W := by
  have hh : Halved Q U b G W W' := by
    refine ⟨hi, ?_, ?_⟩
    · intro j x y
      obtain ⟨μ, θ, p, hp, hsin, hwork, hu⟩ := hforce j x y
      exact loss_of_force (Real.exp_pos x).le (Real.exp_pos y).le
        (hb.valid (j + 1)).1 ((hb.valid (j + 1)).2.trans hB) hp hsin hwork hu
    · intro a t j
      obtain ⟨D, E, F, J, h₁, h₂, h₃, h₄⟩ := hshape a t j
      rw [← hd (j + 1)] at h₂ h₄
      exact change_of_entropy (hb.valid (j + 2)).1 h₁ h₂ h₃ h₄
  exact hh.adjacent h hb hd hv hw

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
