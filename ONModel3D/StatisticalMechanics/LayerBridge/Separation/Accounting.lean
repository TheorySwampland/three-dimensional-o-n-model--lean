module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Averaging with a shared endpoint and an independent middle row,
os/vector/bridge.md, lines 97–118. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

theorem accounting (ρ : Measure X) [IsProbabilityMeasure ρ] {p u v : X → ℝ}
    {m : X → X → ℝ} {C E ε : ℝ}
    (hp : Integrable p ρ) (hu' : Integrable u ρ) (hv : Integrable v ρ)
    (hm : ∀ x, Integrable (m x) ρ)
    (hi : Integrable (fun x => ∫ y, p y - m x y ∂ρ) ρ)
    (h0 : 0 ≤ ∫ x, p x - v x ∂ρ) (hu : (∫ x, p x - u x ∂ρ) ≤ ε)
    (h : ∀ᵐ x ∂ρ, ∀ᵐ y ∂ρ, u x + u y + u x - E ≤ C + (v x + v x + E) + m x y) :
    (∫ x, ∫ y, p y - m x y ∂ρ ∂ρ) ≤ C + 2 * E + 3 * ε := by
  -- The two endpoint terms depend on the same x. Integrate in y first.
  have hx : ∀ᵐ x ∂ρ, (∫ y, p y - m x y ∂ρ) ≤ ε + C + 2 * E + 2 * (v x - u x) := by
    filter_upwards [h] with x hxy
    let d := C + 2 * E + 2 * (v x - u x)
    calc
      _ ≤ ∫ y, p y - u y + d ∂ρ := by
        refine integral_mono_ae (hp.sub' (hm x)) ((hp.sub' hu').fun_add (integrable_const d)) ?_
        filter_upwards [hxy] with y hy
        dsimp only [d]
        linarith only [hy]
      _ ≤ _ := by
        rw [integral_add (hp.sub' hu') (integrable_const d), integral_const, probReal_univ,
          one_smul]
        unfold d
        linarith only [hu]
  have hb := integral_mono_ae hi
    ((integrable_const (ε + C + 2 * E)).fun_add ((hv.sub' hu').const_mul 2)) hx
  rw [integral_add (integrable_const _) ((hv.sub' hu').const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_sub hv hu'] at hb
  rw [integral_sub hp hv] at h0
  rw [integral_sub hp hu'] at hu
  linarith only [hb, h0, hu]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
