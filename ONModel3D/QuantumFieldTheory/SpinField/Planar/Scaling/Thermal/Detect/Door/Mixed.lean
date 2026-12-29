module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Full-lattice estimate for separated deletion factors, bounded readings
and signed local insertions, with a constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K L : Type} [Fintype K] [Fintype L]
  {D : K → Finset LatticeBond} {A : K → Finset Site} {x : L → Site} {g : K → Observable}

omit [Fintype L] in
private theorem spectators {s n : ℕ} {c : ℝ} (hs : 32 * (s : ℝ) ≤ c * n)
    (he : ∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k)
    (hd : ∀ k l, ∀ u ∈ A k, c * n ≤ ‖u - x l‖)
    (hc : ∀ k, Continuous (g k)) (hg : ∀ k, DependsOn (g k) (A k : Set Site))
    (l : L) : Far s (x l) (fun σ => ∏ k, factor β ν (D k) σ * g k σ) := by
  apply Far.prod
  intro k _
  refine ⟨(continuous_factor _ _).fun_mul (hc k), A k, ?_, fun u hu => ?_⟩
  · intro σ τ h
    exact congrArg₂ (· * ·) (factor_depends ν (he k) h) (hg k h)
  · linarith only [hs, hd k l u hu, Nat.cast_nonneg (α := ℝ) s]

private theorem remove_tests (E : L → Finset LatticeBond) (hc : ∀ k, Continuous (g k))
    (hb : ∀ k σ, |g k σ| ≤ 1) :
    (∫ σ, (∏ l, factor β ν (E l) σ) * |∏ k, factor β ν (D k) σ * g k σ| ∂ν.toMeasure) ≤
      ∫ σ, (∏ l, factor β ν (E l) σ) * (∏ k, factor β ν (D k) σ) ∂ν.toMeasure := by
  have h₁ := continuous_finsetProd Finset.univ fun i _ => continuous_factor (β := β) ν (E i)
  have h₂ := continuous_finsetProd Finset.univ fun i _ =>
    (continuous_factor (β := β) ν (D i)).fun_mul (hc i)
  have h₃ := continuous_finsetProd Finset.univ fun i _ => continuous_factor (β := β) ν (D i)
  refine integral_mono ((h₁.fun_mul h₂.abs).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((h₁.fun_mul h₃).integrable_of_hasCompactSupport (.of_compactSpace _)) (fun σ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun l _ => (factor_pos _ _ σ).le))
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => ?_)
  rw [abs_mul, abs_of_pos (factor_pos _ _ σ)]
  exact mul_le_of_le_one_right (factor_pos _ _ σ).le (hb _ _)

theorem mixed_at (ht : Current.BoundedTwist)
    (K L : Type) [Fintype K] [Fintype L] {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ n : ℕ, Mixed β ν K L c C n := by
  obtain ⟨P,hP,h₁⟩ := replace_family ht
  obtain ⟨Q,hQ,h₂⟩ := bundle ht hc
  refine ⟨P ^ Fintype.card L * Q ^ Fintype.card (L ⊕ K), by positivity, ?_⟩
  intro β ν hν n s hs hgap D A x Z g he hm _ ha hx hd hZ hz hg hu hb
  have hsep : Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖ :=
    fun _ _ h => hgap.trans (hx h)
  have hf := h₁ β ν hν L s hs x Z _ hsep hZ hz (spectators (β := β) (ν := ν) hgap he hd hg hu)
  have hh := (remove_tests (ν := ν) (D := D) (fun l => localCut s (x l)) hg hb).trans
    (h₂ β ν hν K L n s hs hgap D A x he hm ha hx hd)
  have hn (l : L) : 0 ≤ prediction β (Z l) s := by
    rw [prediction_wall (hZ _).measurable]
    exact integral_nonneg fun _ => abs_nonneg _
  refine hf.trans ((mul_le_mul_of_nonneg_left hh
    (mul_nonneg (pow_nonneg hP.le _) (Finset.prod_nonneg fun l _ => hn l))).trans_eq ?_)
  exact mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
