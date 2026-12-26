module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Translation
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Translation
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Result
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Integrating the determinant expansion against a matrix coefficient of a finite-dimensional representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N L : ℕ+} {r : ℕ} {τ : Momentum → ℂ}

open scoped ComplexConjugate

theorem integral_partition (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ u v, τ (u + v) = τ u * τ v) (hn : ∀ u, ‖τ u‖ = 1)
    {F : H N → ℂ} (hF : Continuous F) :
    HasSum (fun a => weight r τ a *
      ∫ g : H N, F g * character a g ∂Character.haar (H N))
      (∫ g : H N, F g * partition r τ g ∂Character.haar (H N)) := by
  let b (a : Occupation) := Energy.envelope N.val a * Real.exp (-(r : ℝ) * frequency a)
  have hb : Summable b := Energy.summable N.val hr
  let A (a : Occupation) (g : H N) := F g * (weight r τ a * character a g)
  have hm (a) : Continuous (A a) :=
    hF.mul (continuous_const.mul (continuous_character N a))
  have hi : Integrable (fun g => ∑' a, ‖F g‖ * b a) (Character.haar (H N)) := by
    simp only [hb.tsum_mul_left]
    exact (hF.norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : HasSum (fun a => ∫ g, A a g ∂Character.haar (H N))
      (∫ g : H N, F g * partition r τ g ∂Character.haar (H N)) := by
    refine hasSum_integral_of_dominated_convergence (fun a g => ‖F g‖ * b a)
      (fun a => (hm a).aestronglyMeasurable) (fun a => ae_of_all _ fun g => ?_)
      (ae_of_all _ fun g => hb.mul_left _) hi
      (ae_of_all _ fun g => (phase_sum hr h₀ ha hn g).mul_left (F g))
    dsimp only [A]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (phase_bound hn r a g) (norm_nonneg _)
  have hA (a) : A a = fun g => weight r τ a * (F g * character a g) :=
    funext fun _ => mul_left_comm _ _ _
  simpa only [hA, integral_const_mul] using h

theorem translated {d : ℕ+} {R : Action N d} (hR : IsType R) (hr : 0 < r) (y : Square L) :
    (∫ g : H N, conj (LinearMap.trace ℂ _ (R g.val)) * partition r (translation y) g
      ∂Character.haar (H N)) = Energy.translated R r y := by
  have hF : Continuous (fun g : H N => conj (LinearMap.trace ℂ _ (R g.val))) :=
    Complex.continuous_conj.comp (Character.continuous_trace (Character.continuous_restrict hR))
  have h := integral_partition hr (translation_zero y) (translation_add y) (translation_norm y) hF
  rw [← h.tsum_eq, ← (Energy.translated_sum hR hr y).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [Character.oscillator_rank hR, weight, translation, Energy.term, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
