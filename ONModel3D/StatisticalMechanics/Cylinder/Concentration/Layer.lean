module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Chernoff
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Flow
import Mathlib.Tactic

/-! Aspect-dependent layer tails in the zero-field periodic ensemble, aspect.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open Direction
open Cylinder.Periodic (T slice law continuous_slice)
open PhaseDiagram (torusMean continuous_torusMean)

variable {n : ℕ} [NeZero n] {N L : ℕ+} {β : ℝ}

theorem layer_tail {f : (T n L → Spin N) → SpinSpace N} (hf : Continuous f)
    (hβ : 0 < β)
    (h : ∀ (c : Fin N) (a : ℝ), (∫ σ, Real.exp (a * f σ c) ∂law N L β n) ≤
      Real.exp (3 * n / (2 * β * L.val ^ 2) * a ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    (law N L β n).real {σ | t ≤ ‖f σ‖} ≤
      2 * N.val * Real.exp (-(β * L.val ^ 2 / (6 * n * N.val ^ 2)) * t ^ 2) := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine (vector_tail hf (by positivity : 0 < 3 * n / (2 * β * L.val ^ 2)) h ht).trans_eq ?_
  congr 4
  field_simp
  ring

theorem between (L : ℕ+) (N : ℕ+) (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (j k : ZMod n) {t : ℝ} (ht : 0 ≤ t) :
    (law N L β n).real {σ |
      t ≤ ‖layerMean (slice j σ) - layerMean (slice k σ)‖} ≤
      2 * N.val * Real.exp (-(β * L.val ^ 2 / (6 * n * N.val ^ 2)) * t ^ 2) :=
  layer_tail ((continuous_mean.comp (continuous_slice N L j)).sub
    (continuous_mean.comp (continuous_slice N L k))) hβ (between_exp N L hβ hn hL j k) ht

theorem whole (L : ℕ+) (N : ℕ+) (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (j : ZMod n) {t : ℝ} (ht : 0 ≤ t) :
    (law N L β n).real {σ |
      t ≤ ‖layerMean (slice j σ) - torusMean σ‖} ≤
      2 * N.val * Real.exp (-(β * L.val ^ 2 / (6 * n * N.val ^ 2)) * t ^ 2) :=
  layer_tail ((continuous_mean.comp (continuous_slice N L j)).sub
    (continuous_torusMean N (T n L))) hβ (whole_exp N L hβ hn hL j) ht


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
