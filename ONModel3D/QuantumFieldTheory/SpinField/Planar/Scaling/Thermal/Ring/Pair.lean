module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Harmonic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Two finite-graph observables supported at the ends of a ring.
The same character is used on both ends. This gives the two estimates
of `temperature/wire.md` (2) under the original angular law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open MeasureTheory StatisticalMechanics PhaseDiagram XY FixedCenter.Four
open scoped ComplexConjugate

variable {V I E : Type} [Fintype V] [Fintype I] [Fintype E]
  (g : NonGaussian.Bridge.Graph V E) (π : V → I) (a b : I) {F G : (V → Circle) → ℂ}

/-- Rotating each fibre of the wiring map by an independent angle
multiplies the observable by the specified power of its root angle. -/
def HasWeight (π : V → I) (a : I) (n : ℕ) (F : (V → Circle) → ℂ) : Prop :=
  ∀ z (θ : I → Circle), F ((θ ∘ π) * z) = F z * (θ a : ℂ) ^ n

/-- The wired harmonic controls a pairing of two unwired observables.
Their norms are taken before identifying either endpoint. -/
theorem pair_bound (n : ℕ) (hF : Continuous F) (hG : Continuous G)
    (hf : HasWeight π a n F) (hg : HasWeight π b n G) :
    ‖∫ z, F z * conj (G z) ∂Word.law g.charge g.coupling‖ ≤
      fourier (identify g π).charge g.coupling ((evaluation a / evaluation b) ^ n) *
        Real.sqrt (∫ z, ‖F z‖ ^ 2 ∂Word.law g.charge g.coupling) *
        Real.sqrt (∫ z, ‖G z‖ ^ 2 ∂Word.law g.charge g.coupling) := by
  have hc : Continuous fun z => F z * conj (G z) :=
    hF.mul (Complex.continuous_conj.comp hG)
  have he : ∀ z (θ : I → Circle),
      F ((θ ∘ π) * z) * conj (G ((θ ∘ π) * z)) =
        F z * conj (G z) * (((evaluation a / evaluation b) ^ n) θ : ℂ) := by
    intro z θ
    rw [hf, hg, map_mul, map_pow, ContinuousMonoidHom.pow_apply, Circle.coe_pow]
    change _ = F z * conj (G z) * ((↑(θ a / θ b) : ℂ) ^ n)
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, mul_pow]
    ring
  have h := shape_bound g π _ hc he
  simp only [norm_mul, Complex.norm_conj] at h
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (fourier_nonneg _ g.nonneg _))
  exact (le_abs_self _).trans <| OrderedPhase.Wick.abs_integral_mul_le_sqrt
    ((hF.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hG.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- A pair of charge-four observables with controlled second moments
supplies every entry of the two-window comparison. -/
theorem Wire.of_pair (hF : Continuous F) (hG : Continuous G)
    (hf : HasWeight π a 4 F) (hg : HasWeight π b 4 G) {M : ℝ}
    (h₁ : (∫ z, ‖F z‖ ^ 2 ∂Word.law g.charge g.coupling) ≤ M)
    (h₂ : (∫ z, ‖G z‖ ^ 2 ∂Word.law g.charge g.coupling) ≤ M) :
    Wire M (∫ z, F z * conj (G z) ∂Word.law g.charge g.coupling).re
      (fourier (identify g π).charge g.coupling (evaluation a / evaluation b))
      (fourier (identify g π).charge g.coupling ((evaluation a / evaluation b) ^ 4)) := by
  refine Wire.of_graph (identify g π) a b ⟨_, _, h₁, h₂, ?_⟩
  exact (Complex.abs_re_le_norm _).trans (pair_bound g π a b 4 hF hG hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
