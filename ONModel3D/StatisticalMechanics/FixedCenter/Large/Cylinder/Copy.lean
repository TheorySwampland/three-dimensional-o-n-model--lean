module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Graph
import Mathlib.Probability.ProductMeasure

/-! Disjoint copies of a graph and the product form of layered configurations,
used to tile a periodic cross-section, center-plane/tilt-cost.md, lines 55–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)

variable {N : ℕ+} {i j : Fin N} {C I E : Type} [Fintype C] [Fintype I] [Fintype E]


theorem curry_preserving (C I : Type) [Fintype C] [Fintype I] (N : ℕ+) :
    MeasurePreserving (MeasurableEquiv.curry C I (Spin N)) (prior (C × I) N)
      (Measure.pi fun _ : C => prior I N) := by
  refine ⟨(MeasurableEquiv.curry C I (Spin N)).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (fun (_ : C) (_ : I) => sphereLaw N)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- Integrate layer by layer. -/
theorem integral_curry {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (F : (C → I → Spin N) → 𝕜) :
    ∫ σ, F (Function.curry σ) ∂prior (C × I) N = ∫ x, F x ∂Measure.pi fun _ : C => prior I N :=
  (curry_preserving C I N).integral_comp' F

omit [Fintype I] in
/-- The energy of the disjoint copies indexed by `C`. -/
theorem total_copy (u v : E → I) (J a : E → ℝ) (σ : C × I → Spin N) :
    total i j (fun e : C × E => (e.1, u e.2)) (fun e : C × E => (e.1, v e.2))
      (fun e => J e.2) (fun e => a e.2) σ = ∑ c, total i j u v J a (Function.curry σ c) := by
  simp only [total, Fintype.sum_prod_type, Function.curry]

theorem integral_copy (u v : E → I) (J a : E → ℝ) :
    (∫ σ : C × I → Spin N, Complex.exp (total i j (fun e : C × E => (e.1, u e.2))
      (fun e : C × E => (e.1, v e.2)) (fun e => J e.2) (fun e => a e.2) σ) ∂prior (C × I) N) =
      (∫ σ : I → Spin N, Complex.exp (total i j u v J a σ) ∂prior I N) ^ Fintype.card C := by
  simp only [total_copy, Complex.exp_sum]
  rw [integral_curry (fun x : C → I → Spin N => ∏ c, Complex.exp (total i j u v J a (x c)))]
  exact integral_fintype_prod_eq_pow (fun x : I → Spin N => Complex.exp (total i j u v J a x))

theorem integral_total (h : i ≠ j) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    (∫ σ : I → Spin N, Complex.exp (total i j u v J a σ) ∂prior I N) =
      (twisted (N := N) i j u v J a : ℂ) := by
  have h0 := integral_exp_nonneg (combination_total (N := N) h u v hJ a)
  exact (Complex.ext rfl (Complex.le_def.mp h0).2.symm)

theorem twisted_copy (h : i ≠ j) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    twisted (N := N) i j (fun e : C × E => (e.1, u e.2)) (fun e : C × E => (e.1, v e.2))
      (fun e => J e.2) (fun e => a e.2) = twisted (N := N) i j u v J a ^ Fintype.card C := by
  rw [twisted, integral_copy, integral_total h u v hJ a, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem twisted_pos (h : i ≠ j) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    0 < twisted (N := N) i j u v J a := by
  have h1 := twisted_le (N := N) (i := i) (j := j) (u := fun e : Empty => e.elim) (v := fun e => e.elim)
    (u' := u) (v' := v) (J := fun e => e.elim) (a := fun e => e.elim) (J' := J) (a' := a) h hJ
    (fun e => e.elim) (Equiv.refl I) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
  refine lt_of_lt_of_le ?_ h1
  simp [twisted, total]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
