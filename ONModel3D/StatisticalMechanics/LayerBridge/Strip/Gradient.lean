module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Energy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the trial angles of at most three layers. Cauchy–Schwarz makes
the bound independent of any overlap of their gradients,
os/vector/bridge.md, lines 40–44 and 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter LayerChain
open scoped Topology

variable {K I E : Type} [Fintype K] [Fintype E] {J : E → ℝ} {β M : ℝ}

theorem sum_energy (x y : E → I) (hβ : 0 ≤ β) (hJ : ∀ e, J e ≤ β)
    (g : K → I → ℝ) (t : K → ℝ) (c : ℝ) (_hM : 0 ≤ M)
    (hg : ∀ k, (∑ e, (g k (x e) - g k (y e))^2) ≤ M)
    (ht : ∀ k, |t k| ≤ Real.pi) :
    let f := fun i => c + ∑ k, t k * g k i
    (∑ e, J e * (f (x e) - f (y e))^2) / 2 ≤
      β * (Fintype.card K : ℝ)^2 * Real.pi^2 * M / 2 := by
  intro f
  let d (k : K) (e : E) := g k (x e) - g k (y e)
  have ht₂ : (∑ k, (t k)^2) ≤ (Fintype.card K : ℝ) * Real.pi^2 := by
    refine (Finset.sum_le_sum (g := fun _ => Real.pi^2)
      (fun k _ => sq_le_sq.mpr ((ht k).trans (le_abs_self _)))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hg₂ : (∑ e, ∑ k, (d k e)^2) ≤ (Fintype.card K : ℝ) * M := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => M) (fun k _ => hg k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs (e : E) : (f (x e) - f (y e))^2 ≤
      (∑ k, (t k)^2) * ∑ k, (d k e)^2 := by
    simp only [f, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ t (fun k => d k e)
  apply div_le_div_of_nonneg_right _ zero_le_two
  calc
    _ ≤ ∑ e, β * ((∑ k, (t k)^2) * ∑ k, (d k e)^2) :=
      Finset.sum_le_sum fun e _ => mul_le_mul (hJ e) (hs e) (sq_nonneg _) hβ
    _ = β * ((∑ k, (t k)^2) * ∑ e, ∑ k, (d k e)^2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ β * (((Fintype.card K : ℝ) * Real.pi^2) * ((Fintype.card K : ℝ) * M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ht₂ hg₂ (by positivity) (by positivity)) hβ
    _ = _ := by ring

theorem sum_energy_three (k : Fin 3) (L w : ℕ) (x y : E → I) (hβ : 0 ≤ β)
    (hJ : ∀ e, J e ≤ β) (g : K → I → ℝ) (t : K → ℝ) (c : ℝ) (hK : Fintype.card K ≤ 3)
    (hg : ∀ j, (∑ e, (g j (x e) - g j (y e))^2) ≤ 288 * ((face k L).card : ℝ) / w)
    (ht : ∀ j, |t j| ≤ Real.pi) :
    let f := fun i => c + ∑ j, t j * g j i
    (∑ e, J e * (f (x e) - f (y e))^2) / 2 ≤
      (1296 * β * Real.pi^2 / w) * ((face k L).card : ℝ) := by
  intro f
  have hcard : (Fintype.card K : ℝ)^2 ≤ (3:ℝ)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hK)
  refine (sum_energy x y hβ hJ g t c (by positivity) hg ht).trans ?_
  calc
    _ ≤ β * (3:ℝ)^2 * Real.pi^2 * (288 * ((face k L).card : ℝ) / w) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hβ)
          (sq_nonneg _)) (by positivity)) zero_le_two
    _ = _ := by ring

theorem tendsto_gradient_cost (β : ℝ) :
    Tendsto (fun w : ℕ => 1296 * β * Real.pi^2 / w) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
